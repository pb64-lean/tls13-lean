module
public import TLS13.X509.Certificate
set_option backward.do.legacy true
public section
/- Receiving verification behavior adapted from Go 1.24.8 crypto/x509.
Copyright The Go Authors; BSD-3-Clause. See GO-LICENSE. -/
namespace Tls.PeerTrust.Names
open TLS13.X509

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
    (render : α → String) (matchConstraint : α → Except String Bool) : Except String Nat := do
  let count := count + excluded.size
  if count > 250000 then throw "x509: unknown error"
  for constraint in excluded do
    if ← (matchConstraint constraint).mapError failure then
      throw (failure s!"{kind} {PeerNames.quote name} is excluded by constraint {PeerNames.quote (render constraint)}")
  let count := count + permitted.size
  if count > 250000 then throw "x509: unknown error"
  let mut accepted := true
  for constraint in permitted do
    accepted ← (matchConstraint constraint).mapError failure
    if accepted then break
  unless accepted do throw (failure s!"{kind} {PeerNames.quote name} is not permitted by any constraint")
  return count

private def sanNames (certificate : Certificate) : Except String (Array (Nat × ByteArray)) := do
  let some san := certificate.tbsCertificate.extensions.subjectAltName | return #[]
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

/-- Each CA constrains all SAN-bearing certificates below it, in path and
wire order, rather than only the target leaf or a selected host name. -/
def check (issuer : Certificate) (path : Array Certificate) : Except String Unit := do
  let some extension := issuer.tbsCertificate.extensions.peerRaw.find?
    (fun extension => extension.oid == {arcs := #[2,5,29,30]}) | return ()
  let constraints ← PeerNames.parseConstraints extension.valueDER
  let p := constraints.permitted
  let e := constraints.excluded
  let mut count := 0
  for certificate in path do
    for (kind, bytes) in ← sanNames certificate do
      let name := PeerNames.decodeUTF8Replacing bytes
      if kind == 2 then
        unless (PeerNames.labels? name).isSome do throw s!"x509: cannot parse dnsName {PeerNames.quote name}"
        count ← checkOne count "DNS name" name p.dns e.dns id (PeerNames.matchDomain name)
      else if kind == 1 then
        let some mailbox := PeerNames.mailbox? name | throw "x509: cannot parse rfc822Name {\"\" \"\"}"
        count ← checkOne count "email address" name p.emails e.emails id (PeerNames.matchEmail mailbox)
      else if kind == 6 then
        let parsed ← (PeerURI.parse bytes).mapError (fun _ =>
          s!"x509: internal error: URI SAN {PeerNames.quote name} failed to parse")
        count ← checkOne count "URI" name p.uris e.uris id (PeerNames.matchParsedURI parsed)
      else if kind == 7 then
        count ← checkOne count "IP address" (ipString bytes) p.ips e.ips rangeString
          (fun range => .ok (PeerNames.matchIP bytes range))
  return ()

end Tls.PeerTrust.Names
