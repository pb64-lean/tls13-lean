module

public import TLS13.X509.DER
public import TLS13.X509.PeerQuote
public import TLS13.X509.PeerURI

set_option backward.do.legacy true
public section
/- Receiving verification behavior adapted from Go 1.24.8 crypto/x509.
Copyright The Go Authors; BSD-3-Clause. See GO-LICENSE. -/
namespace TLS13.X509.PeerNames

/-- Go's JSON/string boundary replaces each invalid UTF-8 byte with U+FFFD;
exact original string bytes remain in the enclosing DER value. -/
def decodeUTF8Replacing (bytes : ByteArray) : String := Id.run do
  let mut text := ""
  let mut index := 0
  for _ in [:bytes.size] do
    if index ≥ bytes.size then break
    let first := bytes.get! index
    if first < 128 then
      text := text.push (Char.ofNat first.toNat)
      index := index+1
    else
      let size := if first ≥ 194 && first ≤ 223 then 2
        else if first ≥ 224 && first ≤ 239 then 3
        else if first ≥ 240 && first ≤ 244 then 4 else 0
      let candidate := bytes.extract index (index+size)
      match if size > 0 && index+size ≤ bytes.size then String.fromUTF8? candidate else none with
      | some decoded =>
        text := text ++ decoded
        index := index+size
      | none =>
        text := text.push '�'
        index := index+1
  return text

/-- Source-exact public diagnostic quoting, including nonprintable Unicode
and malformed UTF-8 byte distinctions. -/
def quoteBytes : ByteArray → String := PeerQuote.goQuote

def quote (text : String) : String := quoteBytes text.toUTF8

/-- Byte-counted certificate domain syntax. Escaped URI hosts can contain
arbitrary bytes, so UTF-8 display decoding must not change length limits. -/
def domainValidBytes (bytes : ByteArray) (constraint : Bool := false) : Bool := Id.run do
  if bytes.isEmpty then return constraint
  if bytes.size > 253 || bytes.get! (bytes.size-1) == 46 || (!constraint && bytes.get! 0 == 46) then return false
  let start := if constraint && bytes.get! 0 == 46 then 1 else 0
  let mut length := 0
  for i in [start:bytes.size] do
    if bytes.get! i == 46 then
      if length == 0 || length > 63 then return false
      length := 0
    else length := length+1
  return 0 < length && length ≤ 63

/-- Go's certificate-domain gate deliberately does not impose LDH syntax. -/
def domainValid (text : String) (constraint : Bool := false) : Bool :=
  domainValidBytes text.toUTF8 constraint

/-- ASCII hostname syntax for SNI and constrained URI hosts. The caller
handles IP literals and any leading constraint or trailing root dot. -/
def validDNSHost (host : String) : Bool :=
  !host.isEmpty && host.utf8ByteSize ≤ 253 && (host.splitOn ".").all fun label =>
    !label.isEmpty && label.utf8ByteSize ≤ 63 &&
      !label.startsWith "-" && !label.endsWith "-" &&
      label.toList.all (fun c => c.isAlphanum || c == '-')

/-- The chain verifier's domain parser differs from the parser's length gate. -/
def labels? (text : String) : Option (List String) :=
  if text.isEmpty then some [] else
  let labels := text.splitOn "."
  if labels.all (fun label => !label.isEmpty && label.toUTF8.data.all
      (fun byte => 33 ≤ byte && byte ≤ 126)) then some labels.reverse else none

structure Mailbox where
  localPart : String
  domain : String
  deriving BEq, Inhabited

private def atom (byte : UInt8) : Bool :=
  (48 ≤ byte && byte ≤ 57) || (65 ≤ byte && byte ≤ 90) || (97 ≤ byte && byte ≤ 122) ||
    "!#$%&'*+-/=?^_`{|}~.".toUTF8.data.contains byte

/-- Receiving RFC2821 mailbox grammar, including Go's quoted and unquoted
backslash compatibility. The domain remains case preserving. -/
def mailbox? (text : String) : Option Mailbox := do
  let bytes := text.toUTF8
  if bytes.isEmpty then none else do
  let mut index := 0
  let mut localPart := ByteArray.empty
  if bytes.get! 0 == 34 then
    index := 1
    let mut closed := false
    for _ in [:bytes.size] do
      if index ≥ bytes.size then break
      let byte := bytes.get! index
      index := index + 1
      if byte == 34 then
        closed := true
        break
      else if byte == 92 then
        if index ≥ bytes.size then return ← none
        let escaped := bytes.get! index
        unless (1 ≤ escaped && escaped ≤ 9) || escaped == 11 || escaped == 12 ||
            (14 ≤ escaped && escaped ≤ 127) do return ← none
        localPart := localPart.push escaped
        index := index + 1
      else if (1 ≤ byte && byte ≤ 8) || byte == 11 || byte == 12 ||
          (14 ≤ byte && byte ≤ 33) || (35 ≤ byte && byte ≤ 91) ||
          (93 ≤ byte && byte ≤ 127) then
        localPart := localPart.push byte
      else return ← none
    unless closed do return ← none
  else
    for _ in [:bytes.size] do
      if index ≥ bytes.size then break
      let byte := bytes.get! index
      if byte == 92 then
        index := index + 1
        if index ≥ bytes.size then return ← none
        localPart := localPart.push (bytes.get! index)
        index := index + 1
      else if atom byte then
        localPart := localPart.push byte
        index := index + 1
      else break
    let localText := String.fromUTF8! localPart
    if localPart.isEmpty || localText.startsWith "." || localText.endsWith "." ||
        (localText.splitOn "..").length > 1 then return ← none
  unless index < bytes.size && bytes.get! index == 64 do return ← none
  let domain := String.fromUTF8! (bytes.extract (index+1) bytes.size)
  if domain.isEmpty then return ← none
  let _ ← labels? domain
  return {localPart := String.fromUTF8! localPart, domain}

def matchDomain (domain constraint : String) : Except String Bool := do
  if constraint.isEmpty then return true
  let some domainLabels := labels? domain
    | throw s!"x509: internal error: cannot parse domain {quote domain}"
  let subdomain := constraint.startsWith "."
  let constraint := if subdomain then (constraint.drop 1).toString else constraint
  let some constraintLabels := labels? constraint
    | throw s!"x509: internal error: cannot parse domain {quote constraint}"
  if domainLabels.length < constraintLabels.length ||
      (subdomain && domainLabels.length == constraintLabels.length) then return false
  return (domainLabels.take constraintLabels.length).map String.toLower ==
    constraintLabels.map String.toLower

/-- A permitted subtree must cover the whole SAN. For exclusions also
reject a subtree rooted below the wildcard suffix, even when its first
label differs from the literal `*`. Compare on label boundaries. -/
def overlapsExcludedDNS (name constraint : String) : Except String Bool := do
  if ← matchDomain name constraint then return true
  unless name.startsWith "*." do return false
  let base := if constraint.startsWith "." then (constraint.drop 1).toString else constraint
  matchDomain base (name.drop 2).toString

/-- RFC 5280 §4.2.1.10 gives a bare URI or rfc822Name host an exact
meaning. Only a leading period allows descendants. DNS constraints retain
their suffix semantics. Keep the empty-constraint compatibility rule. -/
private def matchHost (host constraint : String) : Except String Bool := do
  let matchesDomain ← matchDomain host constraint
  return matchesDomain && (constraint.isEmpty || constraint.startsWith "." ||
    host.toLower == constraint.toLower)

def matchEmail (mailbox : Mailbox) (constraint : String) : Except String Bool := do
  if constraint.contains '@' then
    let some wanted := mailbox? constraint
      | throw s!"x509: internal error: cannot parse constraint {quote constraint}"
    return mailbox.localPart == wanted.localPart && mailbox.domain.toLower == wanted.domain.toLower
  else matchHost mailbox.domain constraint

/-- Compatibility projection for callers needing a display host. Production
certificate admission and matching retain `PeerURI.Parsed.host` as bytes. -/
def parseURI (text : String) : Except String String :=
  ((PeerURI.parse text.toUTF8).mapError (fun error => decodeUTF8Replacing error.detail)).map
    (fun parsed => decodeUTF8Replacing parsed.host)

def uriHostBytes (text : String) : Except String ByteArray :=
  ((PeerURI.parse text.toUTF8).mapError (fun error => decodeUTF8Replacing error.detail)).map (·.host)

def renderURI (text : String) : Except String String :=
  ((PeerURI.parse text.toUTF8).mapError (fun error => decodeUTF8Replacing error.detail)).map
    (fun parsed => decodeUTF8Replacing (PeerURI.render parsed))

/-- A URI subtree names a DNS host or a leading-dot domain. Empty subtrees
are retained for the receiving verifier and rejected by strict validation. -/
def checkURIConstraint (constraint : String) : Except String Unit := do
  if constraint.isEmpty then return ()
  let host := if constraint.startsWith "." then (constraint.drop 1).toString else constraint
  if (PeerIP.parseAddr host.toUTF8).isOk then
    throw s!"x509: failed to parse URI constraint {quote constraint}: cannot be IP address"
  unless validDNSHost host do throw s!"x509: failed to parse URI constraint {quote constraint}"

/-- Extract the host before matching. Go compatibility allows a relative
authority and preserves raw host bytes for its empty-constraint rule. -/
def constraintHost (parsed : PeerURI.Parsed) (strictURI : Bool := true) : Except String ByteArray := do
  let uri := PeerQuote.goQuote (PeerURI.render parsed)
  if strictURI && parsed.scheme.isEmpty then
    throw s!"URI without scheme ({uri}) cannot be matched against constraints"
  let host ← if parsed.host.data.contains 58 && !PeerURI.ends parsed.host 93 then
      ((PeerIP.splitHostPort parsed.host).mapError decodeUTF8Replacing).map (·.1)
    else pure parsed.host
  if host.isEmpty then throw s!"URI with empty host ({uri}) cannot be matched against constraints"
  if (PeerIP.parseAddr host).isOk || (PeerURI.starts host "[".toUTF8 && PeerURI.ends host 93) then
    throw s!"URI with IP ({uri}) cannot be matched against constraints"
  if strictURI && !(String.fromUTF8? host).any validDNSHost then
    throw s!"URI with invalid DNS host ({uri}) cannot be matched against constraints"
  return host

def matchParsedURI (parsed : PeerURI.Parsed) (constraint : String) (strictURI : Bool := true) :
    Except String Bool := do
  let host ← constraintHost parsed strictURI
  if constraint.isEmpty then return true
  let some text := String.fromUTF8? host
    | throw s!"x509: internal error: cannot parse domain {quoteBytes host}"
  matchHost text constraint

def matchURI (uri constraint : String) (strictURI : Bool := true) : Except String Bool := do
  let parsed ← (PeerURI.parse uri.toUTF8).mapError (fun error => decodeUTF8Replacing error.detail)
  checkURIConstraint constraint
  matchParsedURI parsed constraint strictURI

theorem matchParsedURI_empty (parsed : PeerURI.Parsed) :
    matchParsedURI parsed "" = (constraintHost parsed).map (fun _ => true) := by
  unfold matchParsedURI
  cases constraintHost parsed <;> rfl

/-- Successful matching retains the actual URI-specific host gates. A
nonempty constraint additionally retains the decoded domain and its successful
production domain comparison; the empty-constraint source rule is explicit. -/
theorem matchParsedURI_source {parsed : PeerURI.Parsed} {constraint : String}
    (accepted : matchParsedURI parsed constraint = .ok true) :
    ∃ host, constraintHost parsed = .ok host ∧
      (constraint.isEmpty = true ∨ ∃ text, String.fromUTF8? host = some text ∧
        matchDomain text constraint = .ok true) := by
  cases checked : constraintHost parsed with
  | error error => simp [matchParsedURI,checked,Bind.bind,Except.bind] at accepted
  | ok host =>
    refine ⟨host,rfl,?_⟩
    by_cases empty : constraint.isEmpty = true
    · exact Or.inl empty
    · right
      cases decoded : String.fromUTF8? host with
      | none => simp [matchParsedURI,checked,empty,decoded,Bind.bind,Except.bind,Pure.pure,Except.pure] at accepted
      | some text =>
        refine ⟨text, rfl, ?_⟩
        cases matched : matchDomain text constraint with
        | error => simp [matchParsedURI, checked, empty, decoded, matchHost, matched,
            Bind.bind, Except.bind, Pure.pure, Except.pure] at accepted
        | ok result =>
          cases result
          · simp [matchParsedURI, checked, empty, decoded, matchHost, matched,
              Bind.bind, Except.bind, Pure.pure, Except.pure] at accepted
          · rfl

def ascii (bytes : ByteArray) : Bool := bytes.data.all (· ≤ 127)

end TLS13.X509.PeerNames

namespace TLS13.X509

def OID.commonName : OID := { arcs := #[2, 5, 4, 3] }

/-- One AttributeTypeAndValue from an X.500 Name. `value` retains the exact
typed DER value; `text` is populated for supported string encodings. -/
structure NameAttribute where
  oid : OID
  value : DER.TLV
  text : Option String
  deriving BEq, Inhabited


/-- Raw Go Name string bytes for application identity. T61String is deliberately
not UTF-8 normalized before policy lookup or parent-user construction. -/
def NameAttribute.peerTextBytes (attr : NameAttribute) : ByteArray :=
  if attr.value.tag == {tagClass := .universal, constructed := false, number := 20} then
    attr.value.contents
  else attr.text.map String.toUTF8 |>.getD .empty

structure RelativeDistinguishedName where
  attributes : Array NameAttribute
  deriving BEq, Inhabited

/-- Parsed Name plus the load-bearing byte-exact Name SEQUENCE. -/
structure Name where
  encoded : ByteArray
  rdns : Array RelativeDistinguishedName
  commonNames : Array String
  deriving BEq, Inhabited

namespace Name

def decodeAscii (bytes : ByteArray) (context : String) : Except String String := do
  for octet in bytes do
    if octet > 0x7f then
      throw s!"{context} is not IA5/ASCII"
  pure (String.fromUTF8! bytes)

private def isPrintableStringOctet (octet : UInt8) : Bool :=
  (octet ≥ 0x41 && octet ≤ 0x5a) ||
  (octet ≥ 0x61 && octet ≤ 0x7a) ||
  (octet ≥ 0x30 && octet ≤ 0x39) ||
  octet == 0x20 || octet == 0x27 || octet == 0x28 || octet == 0x29 ||
  octet == 0x2b || octet == 0x2c || octet == 0x2d || octet == 0x2e ||
  octet == 0x2f || octet == 0x3a || octet == 0x3d || octet == 0x3f

private def decodePrintableString (bytes : ByteArray) : Except String String := do
  for octet in bytes do
    unless isPrintableStringOctet octet do
      throw "Name PrintableString contains a forbidden character"
  pure (String.fromUTF8! bytes)

private def validUnicodeScalar (codepoint : Nat) : Bool :=
  codepoint ≤ 0x10ffff && !(codepoint ≥ 0xd800 && codepoint ≤ 0xdfff)

private def decodeBmpString (bytes : ByteArray) : Except String String := do
  if bytes.size % 2 != 0 then
    throw "Name BMPString has odd length"
  let mut result := ""
  for index in [0:bytes.size / 2] do
    let offset := index * 2
    let codepoint := (bytes.get! offset).toNat <<< 8 ||| (bytes.get! (offset + 1)).toNat
    unless validUnicodeScalar codepoint do
      throw "Name BMPString contains an invalid Unicode scalar"
    result := result.push (Char.ofNat codepoint)
  pure result

private def decodeUniversalString (bytes : ByteArray) : Except String String := do
  if bytes.size % 4 != 0 then
    throw "Name UniversalString length is not a multiple of four"
  let mut result := ""
  for index in [0:bytes.size / 4] do
    let offset := index * 4
    let codepoint :=
      (bytes.get! offset).toNat <<< 24 |||
      (bytes.get! (offset + 1)).toNat <<< 16 |||
      (bytes.get! (offset + 2)).toNat <<< 8 |||
      (bytes.get! (offset + 3)).toNat
    unless validUnicodeScalar codepoint do
      throw "Name UniversalString contains an invalid Unicode scalar"
    result := result.push (Char.ofNat codepoint)
  pure result

private def decodeNameText (value : DER.TLV) : Except String (Option String) := do
  if value.tag.tagClass != .universal || value.tag.constructed then
    return none
  match value.tag.number with
  | 12 =>
    let some text := String.fromUTF8? value.contents
      | throw "Name UTF8String contains malformed UTF-8"
    pure (some text)
  | 19 => pure (some (← decodePrintableString value.contents))
  | 22 => pure (some (← decodeAscii value.contents "Name IA5String"))
  | 28 => pure (some (← decodeUniversalString value.contents))
  | 30 => pure (some (← decodeBmpString value.contents))
  | _ => pure none

private def byteArrayLess (left right : ByteArray) : Bool := Id.run do
  let common := min left.size right.size
  for index in [0:common] do
    let a := left.get! index
    let b := right.get! index
    if a < b then return true
    if a > b then return false
  return left.size < right.size

/-- RFC 5280 Appendix A.1 assigns DirectoryString syntax to these X.520
attributes. Unknown attribute types can still carry opaque DER values. -/
private def requiresDirectoryString (oid : OID) : Bool :=
  oid.arcs.size == 4 && #[2,5,4].isPrefixOf oid.arcs &&
    #[3,4,7,8,10,11,12,41,42,43,44,65].contains oid.arcs[3]!

private def parseNameAttribute (value : DER.TLV) : Except String NameAttribute := do
  value.requireTag DER.Tag.sequence "AttributeTypeAndValue"
  let (oidValue, reader) ← value.reader.readTLV
  let oid ← oidValue.asOID
  let (attributeValue, reader) ← reader.readTLV
  reader.requireEnd "AttributeTypeAndValue"
  if requiresDirectoryString oid then
    let tag := attributeValue.tag
    unless tag.tagClass == .universal && !tag.constructed && #[12,19,20,28,30].contains tag.number do
      throw s!"Name attribute {oid} must use a DirectoryString encoding"
    -- Existing CA names can exceed the DirectoryString issuance limit.
    if attributeValue.contents.isEmpty then throw s!"Name attribute {oid} must not be empty"
  let text ← decodeNameText attributeValue
  pure { oid, value := attributeValue, text }

def ofTLV (value : DER.TLV) : Except String Name := do
  value.requireTag DER.Tag.sequence "Name"
  let mut reader := value.reader
  let mut rdns := #[]
  let mut commonNames := #[]
  while !reader.atEnd do
    let (rdnValue, next) ← reader.readTLV
    rdnValue.requireTag DER.Tag.set "RelativeDistinguishedName"
    let mut attributeReader := rdnValue.reader
    if attributeReader.atEnd then
      throw "RelativeDistinguishedName SET must not be empty"
    let mut attributes := #[]
    let mut previousEncoding : Option ByteArray := none
    while !attributeReader.atEnd do
      let (attributeValue, nextAttribute) ← attributeReader.readTLV
      match previousEncoding with
      | some previous =>
        if byteArrayLess attributeValue.encoded previous then
          throw "RelativeDistinguishedName SET is not in DER lexicographic order"
      | none => pure ()
      let parsedAttribute ← parseNameAttribute attributeValue
      if parsedAttribute.oid == OID.commonName then
        let some text := parsedAttribute.text
          | throw "commonName uses an unsupported DirectoryString encoding"
        commonNames := commonNames.push text
      attributes := attributes.push parsedAttribute
      previousEncoding := some attributeValue.encoded
      attributeReader := nextAttribute
    rdns := rdns.push { attributes }
    reader := next
  pure { encoded := value.encoded, rdns, commonNames }

/-- Parse names as the receiving X.509 parser does: empty/long common names,
empty RDNs, and source-order sets are permitted. Every attribute is a supported
ASN.1 string, irrespective of its OID. The original TLV remains retained. -/
def ofPeerTLV (value : DER.TLV) : Except String Name := do
  value.requireTag DER.Tag.sequence "Name"
  let mut reader := value.reader
  let mut rdns := #[]
  let mut commonNames := #[]
  while !reader.atEnd do
    let (rdn, next) ← reader.readTLV
    rdn.requireTag DER.Tag.set "RelativeDistinguishedName"
    let mut cursor := rdn.reader
    let mut attributes := #[]
    while !cursor.atEnd do
      let (attributeValue, rest) ← cursor.readTLV
      attributeValue.requireTag DER.Tag.sequence "AttributeTypeAndValue"
      let (oidValue, fields) ← attributeValue.reader.readTLV
      let oid ← oidValue.asOID
      let (textValue, _) ← fields.readTLV
      unless textValue.tag.tagClass == .universal && !textValue.tag.constructed do
        throw "unsupported Name string type"
      let text ← match textValue.tag.number with
        | 20 => pure (PeerNames.decodeUTF8Replacing textValue.contents)
        | 19 => do
          for octet in textValue.contents do
            unless isPrintableStringOctet octet || octet == 42 || octet == 38 do
              throw "invalid PrintableString"
          pure (String.fromUTF8! textValue.contents)
        | 18 => do
          for octet in textValue.contents do
            unless (octet ≥ 48 && octet ≤ 57) || octet == 32 do
              throw "invalid NumericString"
          pure (String.fromUTF8! textValue.contents)
        | 30 => do
          let bytes := textValue.contents
          unless bytes.size % 2 == 0 do throw "invalid BMPString"
          let length := if bytes.size ≥ 2 && bytes.get! (bytes.size-1) == 0 &&
              bytes.get! (bytes.size-2) == 0 then bytes.size-2 else bytes.size
          let mut output := ""
          let mut index := 0
          while index < length do
            let unit := (bytes.get! index).toNat * 256 + (bytes.get! (index+1)).toNat
            index := index + 2
            if unit ≥ 0xd800 && unit ≤ 0xdbff && index < length then
              let nextUnit := (bytes.get! index).toNat * 256 + (bytes.get! (index+1)).toNat
              if nextUnit ≥ 0xdc00 && nextUnit ≤ 0xdfff then
                output := output.push (Char.ofNat (0x10000 + (unit-0xd800)*1024 + nextUnit-0xdc00))
                index := index + 2
              else output := output.push '�'
            else if unit ≥ 0xd800 && unit ≤ 0xdfff then output := output.push '�'
            else output := output.push (Char.ofNat unit)
          pure output
        | 12 | 22 => do
          let some text ← decodeNameText textValue | throw "invalid Name string"
          pure text
        | _ => throw "unsupported Name string type"
      if oid == OID.commonName then commonNames := commonNames.push text
      attributes := attributes.push {oid, value := textValue, text := some text}
      cursor := rest
    rdns := rdns.push {attributes}
    reader := next
  pure {encoded := value.encoded, rdns, commonNames}

/-- An explicitly tagged directoryName contains exactly one Name. -/
def decode (bytes : ByteArray) : Except String Name := do
  ofTLV (← DER.decode bytes)

/-- Only the comparison key is normalized. OIDs and RDN boundaries remain
significant. Uninterpreted attribute types retain the entire typed value. -/
inductive AttributeKey where
  | text (oid : Array Nat) (value : String)
  | exact (oid : Array Nat) (encoded : Array UInt8)
  deriving BEq, ReflBEq, LawfulBEq, Ord, Inhabited

private def attributeKey (attr : NameAttribute) : Option AttributeKey := do
  let tag := attr.value.tag
  if tag.tagClass == .universal && !tag.constructed then
    if #[12, 19, 28, 30].contains tag.number then
      -- The decoders transcode PrintableString, UTF8String, UniversalString
      -- and BMPString to Unicode. TeletexString retains its typed DER.
      return .text attr.oid.arcs (← PeerUnicode.prepareDirectoryString (← attr.text))
    if tag.number == 22 && attr.oid.arcs == #[0,9,2342,19200300,100,1,25] then
      -- RFC 5280 §7.3 compares domainComponent IA5Strings ignoring ASCII case.
      return .text attr.oid.arcs (← attr.text).toLower
  return .exact attr.oid.arcs attr.value.encoded.data

/-- RFC 5280 §7.1. Sort *after* preparing the values because DER SET order
depends on string tags and lengths. Retain multiplicity and RDN sequence.
A prohibited value makes the entire name unavailable for matching. -/
def comparisonKey (name : Name) : Option (Array (Array AttributeKey)) :=
  name.rdns.mapM fun rdn => do
    let attributes ← rdn.attributes.mapM attributeKey
    return attributes.mergeSort fun a b => (compare a b).isLE

/-- Two failed preparations must never identify a common issuer. -/
def matchesKey (name : Name) (key : Option (Array (Array AttributeKey))) : Bool :=
  key.isSome && name.comparisonKey == key

end Name
end TLS13.X509

namespace TLS13.X509.PeerNames

structure IPRange where
  address : ByteArray
  mask : ByteArray
  deriving BEq, Inhabited

structure ConstraintSet where
  dns : Array String := #[]
  emails : Array String := #[]
  uris : Array String := #[]
  ips : Array IPRange := #[]
  directoryNames : Array Name := #[]
  deriving BEq, Inhabited

structure Constraints where
  permitted : ConstraintSet := {}
  excluded : ConstraintSet := {}
  unhandled : Bool := false
  deriving BEq, Inhabited

private def validMask (bytes : ByteArray) : Bool := Id.run do
  let mut zero := false
  for byte in bytes do
    if zero then
      if byte != 0 then return false
    else if byte == 255 then pure ()
    else if #[0,128,192,224,240,248,252,254].contains byte then zero := true
    else return false
  return true

private def subtrees (bytes : ByteArray) : Except String (ConstraintSet × Bool) := do
  let mut result : ConstraintSet := {}
  let mut unhandled := false
  let mut reader : DER.Reader := {bytes}
  while !reader.atEnd do
    let (sequence, next) ← reader.readTLV
    sequence.requireTag DER.Tag.sequence "x509: invalid NameConstraints extension"
    let (name, fields) ← sequence.reader.readTLV
    -- The only supported BaseDistance is minimum zero. Reject maximum,
    -- repeated fields and unknown trailing fields even for unknown name forms.
    if !fields.atEnd then
      let (minimum, rest) ← fields.readTLV
      minimum.requireTag {tagClass := .contextSpecific, constructed := false, number := 0}
        "x509: unsupported GeneralSubtree maximum or invalid minimum"
      unless minimum.contents == ByteArray.mk #[0] do
        throw "x509: GeneralSubtree minimum must be zero"
      rest.requireEnd "x509: GeneralSubtree maximum must be absent"
    if name.tag.tagClass == .contextSpecific && name.tag.number == 4 then
      unless name.tag.constructed do throw "x509: invalid directoryName constraint"
      let directory ← Name.decode name.contents
      result := {result with directoryNames := result.directoryNames.push directory}
    else if name.tag == {tagClass := .contextSpecific, constructed := false, number := 7} then
      unless name.contents.size == 8 || name.contents.size == 32 do
        throw s!"x509: IP constraint contained value of length {name.contents.size}"
      let n := name.contents.size / 2
      let mask := name.contents.extract n name.contents.size
      unless validMask mask do throw "x509: IP constraint contained invalid mask"
      result := {result with ips := result.ips.push {address := name.contents.extract 0 n, mask}}
    else if name.tag.tagClass == .contextSpecific && !name.tag.constructed &&
        (name.tag.number == 1 || name.tag.number == 2 || name.tag.number == 6) then
      unless ascii name.contents do throw "x509: invalid constraint value: x509: IA5String contains invalid character"
      let text := String.fromUTF8! name.contents
      if name.tag.number == 1 then
        unless (if text.contains '@' then (mailbox? text).isSome else domainValid text true) do
          throw s!"x509: failed to parse rfc822Name constraint {quote text}"
        result := {result with emails := result.emails.push text}
      else if name.tag.number == 2 then
        unless domainValid text true do throw s!"x509: failed to parse dnsName constraint {quote text}"
        result := {result with dns := result.dns.push text}
      else
        checkURIConstraint text
        result := {result with uris := result.uris.push text}
    else unhandled := true
    reader := next
  return (result, unhandled)

def parseConstraints (bytes : ByteArray) : Except String Constraints := do
  let value ← DER.decode bytes
  value.requireTag DER.Tag.sequence "x509: invalid NameConstraints extension"
  let mut reader := value.reader
  let mut permitted := ByteArray.empty
  let mut excluded := ByteArray.empty
  if !reader.atEnd then
    let (field, next) ← reader.readTLV
    if field.tag == {tagClass := .contextSpecific, constructed := true, number := 0} then
      if field.contents.isEmpty then throw "x509: empty permittedSubtrees"
      permitted := field.contents
      reader := next
  if !reader.atEnd then
    let (field, next) ← reader.readTLV
    field.requireTag {tagClass := .contextSpecific, constructed := true, number := 1}
      "x509: invalid NameConstraints extension"
    if field.contents.isEmpty then throw "x509: empty excludedSubtrees"
    excluded := field.contents
    reader := next
  reader.requireEnd "x509: invalid NameConstraints extension"
  if permitted.isEmpty && excluded.isEmpty then throw "x509: empty name constraints extension"
  let (permitSet, unhandledA) ← subtrees permitted
  let (excludeSet, unhandledB) ← subtrees excluded
  return {permitted := permitSet, excluded := excludeSet, unhandled := unhandledA || unhandledB}

def matchIP (address : ByteArray) (range : IPRange) : Bool :=
  address.size == range.address.size && address.size == range.mask.size &&
    (List.range address.size).all fun i =>
      address.get! i &&& range.mask.get! i == range.address.get! i &&& range.mask.get! i

end TLS13.X509.PeerNames
