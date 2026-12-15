module
public import TLS13.X509.Certificate
set_option backward.do.legacy true
public section
/- Receiving verification behavior adapted from Go 1.24.8 crypto/x509.
Copyright The Go Authors; BSD-3-Clause. See GO-LICENSE. -/
namespace TLS13.X509.NameConstraints

private def hex (n : Nat) : String :=
  let digits := "0123456789abcdef".toUTF8
  let raw := String.ofList ((List.range 4).reverse.map fun i =>
    Char.ofNat ((digits.get! ((n / 16^i) % 16)).toNat))
  let trimmed := (raw.dropWhile (· == '0')).toString
  if trimmed.isEmpty then "0" else trimmed

/-- net.IP.String's IPv4 and canonical compressed IPv6 presentation. -/
def ipString (bytes : ByteArray) : String := Id.run do
  let mapped := bytes.size == 16 && (List.range 10).all (fun i => bytes.get! i == 0) &&
    bytes.get! 10 == 255 && bytes.get! 11 == 255
  if bytes.size == 4 || mapped then
    let start := if mapped then 12 else 0
    return String.intercalate "." ((List.range 4).map fun i => toString (bytes.get! (start+i)).toNat)
  let words := (List.range 8).map fun i => (bytes.get! (2*i)).toNat*256 + (bytes.get! (2*i+1)).toNat
  let mut bestStart := 0
  let mut bestSize := 0
  let mut runStart := 0
  let mut runSize := 0
  for i in [:8] do
    if words[i]! == 0 then
      if runSize == 0 then runStart := i
      runSize := runSize + 1
      if runSize > bestSize then
        bestStart := runStart
        bestSize := runSize
    else runSize := 0
  if bestSize < 2 then return String.intercalate ":" (words.map hex)
  return String.intercalate ":" ((words.take bestStart).map hex) ++ "::" ++
    String.intercalate ":" ((words.drop (bestStart+bestSize)).map hex)

private def rangeString (range : PeerNames.IPRange) : String :=
  let prefixBits : Nat := range.mask.data.foldl (fun n b => n + (List.range 8).countP
    (fun bit => b &&& (1 <<< UInt8.ofNat bit) != 0)) 0
  let masked := ByteArray.mk (range.address.data.mapIdx fun i byte => byte &&& range.mask.get! i)
  s!"{ipString masked}/{prefixBits}"

private def failure (detail : String) : String :=
  "x509: a root or intermediate certificate is not authorized to sign for this name: " ++ detail

/-- Count entire constraint lists before searching them, matching Go's work
limit even when an early permitted entry will match. -/
def checkOne {α : Type} (count : Nat) (kind name : String) (permitted excluded : Array α)
    (render : α → String) (matchConstraint : α → Except String Bool)
    (matchExcluded : α → Except String Bool := matchConstraint) : Except String Nat := do
  let count := count + excluded.size
  if count > 250000 then throw "x509: unknown error"
  for constraint in excluded do
    if ← (matchExcluded constraint).mapError failure then
      throw (failure s!"{kind} {PeerNames.quote name} is excluded by constraint {PeerNames.quote (render constraint)}")
  let count := count + permitted.size
  if count > 250000 then throw "x509: unknown error"
  let mut accepted := true
  for constraint in permitted do
    accepted ← (matchConstraint constraint).mapError failure
    if accepted then break
  unless accepted do throw (failure s!"{kind} {PeerNames.quote name} is not permitted by any constraint")
  return count

/-- Preserve SAN wire order for diagnostics. When there is no SAN, §4.2.1.10
requires constrained rfc822Name checks on legacy subject emailAddress fields. -/
private def names (certificate : Certificate) (constrainEmail : Bool) :
    Except String (Array (Nat × ByteArray)) := do
  let some san := certificate.tbsCertificate.extensions.subjectAltName | do
    unless constrainEmail do return #[]
    let mut addresses := #[]
    for rdn in certificate.tbsCertificate.subject.rdns do
      for attr in rdn.attributes do
        if attr.oid.arcs == #[1,2,840,113549,1,9,1] then
          attr.value.requireTag {tagClass := .universal, constructed := false, number := 22}
            "x509: invalid subject emailAddress"
          unless PeerNames.ascii attr.value.contents do throw "x509: invalid subject emailAddress"
          addresses := addresses.push (1,attr.value.contents)
    return addresses
  if san.value.rawValue.isEmpty then
    return san.value.dnsNames.map (fun name => (2,name.toUTF8)) ++
      san.value.emailAddresses.map (fun name => (1,name.toUTF8)) ++
      san.value.ipAddresses.map (fun name => (7,name)) ++
      san.value.uris.map (fun name => (6,name.toUTF8))
  let (sequence, _) ← ({bytes := san.value.rawValue} : DER.Reader).readTLV
  let mut reader := sequence.reader
  let mut names := #[]
  while !reader.atEnd do
    let (value, next) ← reader.readTLV
    if value.tag.tagClass == .contextSpecific && !value.tag.constructed then
      names := names.push (value.tag.number, value.contents)
    reader := next
  return names

/-- Both certificate decoders supply the structured value. Retain support for
callers that construct extension records with only the original DER. -/
private def constraints? (extensions : Extensions) : Except String (Option PeerNames.Constraints) := do
  if let some parsed := extensions.nameConstraints then return some parsed
  let some extension := extensions.peerRaw.find? (fun e => e.oid == OID.nameConstraints)
    | return none
  return some (← PeerNames.parseConstraints extension.valueDER)

/-- Enforce this issuer's permitted and excluded subtrees on the entire
leaf-first prefix. A self-issued rollover certificate at any position above
the leaf remains an issuer, but its own names are exempt (RFC 5280 §6.1.3). -/
def check (issuer : Certificate) (path : Array Certificate)
    (allowEmptyHostConstraints : Bool := false) (strictURI : Bool := true) : Except String Unit := do
  let some constraints ← constraints? issuer.tbsCertificate.extensions | return ()
  let p := constraints.permitted
  let e := constraints.excluded
  unless allowEmptyHostConstraints do
    if p.emails.contains "" || e.emails.contains "" || p.uris.contains "" || e.uris.contains "" then
      throw "x509: empty URI or email host constraint"
  -- Structured constraints may have been supplied without the DER decoder.
  for constraint in p.uris do PeerNames.checkURIConstraint constraint
  for constraint in e.uris do PeerNames.checkURIConstraint constraint
  let mut count := 0
  for index in [:path.size] do
    let certificate := path[index]!
    if index != 0 && certificate.isSelfIssued then continue
    for (kind, bytes) in ← names certificate (!p.emails.isEmpty || !e.emails.isEmpty) do
      let name := PeerNames.decodeUTF8Replacing bytes
      if kind == 2 then
        unless (PeerNames.labels? name).isSome do throw s!"x509: cannot parse dnsName {PeerNames.quote name}"
        count ← checkOne count "DNS name" name p.dns e.dns id (PeerNames.matchDomain name)
          (PeerNames.overlapsExcludedDNS name)
      else if kind == 1 then
        let some mailbox := PeerNames.mailbox? name | throw "x509: cannot parse rfc822Name {\"\" \"\"}"
        count ← checkOne count "email address" name p.emails e.emails id (PeerNames.matchEmail mailbox)
      else if kind == 6 then
        let parsed ← (PeerURI.parse bytes).mapError (fun _ =>
          s!"x509: internal error: URI SAN {PeerNames.quote name} failed to parse")
        count ← checkOne count "URI" name p.uris e.uris id
          (fun constraint => PeerNames.matchParsedURI parsed constraint strictURI)
      else if kind == 7 then
        unless bytes.size == 4 || bytes.size == 16 do throw "x509: invalid IP address length"
        count ← checkOne count "IP address" (ipString bytes) p.ips e.ips rangeString
          (fun range => .ok (PeerNames.matchIP bytes range))
  return ()

end TLS13.X509.NameConstraints
