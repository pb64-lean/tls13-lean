module
public import Tls.PeerTrust
public section
open TLS13.X509 Tls

private def resolveFixture (path : String) : IO String := do
  if ← System.FilePath.pathExists path then pure path
  else pure ("../tls13-lean+/" ++ path)

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def need {α : Type} (value : Except String α) : IO α :=
  match value with
  | .ok result => pure result
  | .error error => throw (IO.userError error)

private def readCert (base name : String) : IO Certificate := do
  let text ← IO.FS.readFile s!"{base}/{name}.pem"
  let bytes ← need (PEM.decodeCertificates text)
  unless bytes.size == 1 do throw (IO.userError "expected one certificate")
  need (Certificate.decodePeer bytes[0]!)

private def errorIs {α : Type} (value : Except String α) (wanted : String) : Bool :=
  match value with
  | .error actual => actual == wanted
  | .ok _ => false

private def names : IO Unit := do
  check (PeerNames.domainValid "*.example.test") "wildcard domain grammar"
  check (!PeerNames.domainValid "a..example.test") "empty domain label"
  check (!PeerNames.domainValid "example.test.") "absolute domain parse rejection"
  check (PeerNames.domainValid "" true && !PeerNames.domainValid "") "empty constraint only"
  check (← need (PeerNames.matchDomain "A.Example.Test" ".example.test")) "DNS case and strict subdomain"
  check (!(← need (PeerNames.matchDomain "example.test" ".example.test"))) "apex constraint rejection"
  check (← need (PeerNames.matchDomain "example.test" "")) "empty constraint accepts any name"
  let some mailbox := PeerNames.mailbox? "\"a b\"@EXAMPLE.test" | throw (IO.userError "quoted mailbox")
  check (← need (PeerNames.matchEmail mailbox "\"a b\"@example.test")) "mailbox domain case"
  check (!(← need (PeerNames.matchEmail mailbox "\"A b\"@example.test"))) "mailbox local case"
  check ((PeerNames.mailbox? "a..b@example.test").isNone) "mailbox consecutive dot"
  check ((PeerNames.mailbox? "user@").isNone) "mailbox missing domain"
  check (← need (PeerNames.matchURI "https://client.example.test:8443/path" ".example.test")) "URI host with port"
  check (← need (PeerNames.matchURI "//client.example.test/path" ".example.test" (strictURI := false)))
    "Go relative authority URI"
  check (errorIs (PeerNames.matchURI "urn:client:read" ".example.test")
    "URI with empty host (\"urn:client:read\") cannot be matched against constraints") "opaque constrained URI"
  check (!(PeerNames.matchURI "https://:443/x" ".example.test").isOk) "port without URI host"
  check (errorIs (PeerNames.matchURI "https://127.0.0.1/x" ".example.test")
    "URI with IP (\"https://127.0.0.1/x\") cannot be matched against constraints") "IP constrained URI"
  check ((PeerNames.parseURI "https://host.test/%zz").isOk == false) "malformed URI path escape"
  check ((PeerNames.parseURI "https://host.test:bad/x").isOk == false) "malformed URI port"
  check ((PeerNames.parseURI "https://[broken]/x").isOk == false) "malformed IPv6 URI"
  check ((← need (PeerNames.parseURI "https://[fe80::1%25en%20zero]/x")) == "[fe80::1%en zero]") "IPv6 escaped zone"
  check ((← need (PeerNames.renderURI "HTTPS://user:p%61ss@example.test/a b?x=1#c d")) ==
    "https://user:pass@example.test/a%20b?x=1#c%20d") "source URI presentation"
  check ((← need (PeerNames.renderURI "https://[fe80::1%25en%20zero]/x")) ==
    "https://[fe80::1%25en%20zero]/x") "URI zone presentation"
  check ((← need (PeerNames.parseURI "https://[fe80::1%25en%25extra]/x")) == "[fe80::1%en%extra]") "IPv6 percent in zone"
  check ((← need (PeerNames.renderURI "https://host.test/a%2fb")) == "https://host.test/a%2fb") "raw valid path escape retained"
  check ((← need (PeerNames.renderURI "https://u%ff:p%fe@%ff.test/a%ff b#c%fe d")) ==
    "https://u%FF:p%FE@%FF.test/a%FF%20b#c%FE%20d") "URI raw byte presentation"
  check (errorIs (PeerNames.matchURI "HTTPS://127.0.0.1/a b" ".example.test")
    "URI with IP (\"https://127.0.0.1/a%20b\") cannot be matched against constraints") "normalized URI diagnostic"
  check (errorIs (PeerNames.matchURI "https://[::1]:443/x" ".example.test")
    "URI with IP (\"https://[::1]:443/x\") cannot be matched against constraints") "IPv6 port constraint"
  check (errorIs (PeerNames.matchURI "https://[fe80::1%25en0]:443/x" ".example.test")
    "URI with IP (\"https://[fe80::1%25en0]:443/x\") cannot be matched against constraints") "IPv6 zone port constraint"
  check (errorIs (PeerNames.matchURI "https://%ff.test/x" ".example.test" (strictURI := false))
    "x509: internal error: cannot parse domain \"\\xff.test\"") "invalid UTF8 domain diagnostic"
  check (← need (PeerNames.matchURI "https://%ff.test/x" "" (strictURI := false)))
    "Go empty URI constraint precedes domain syntax"
  check (errorIs (PeerNames.matchURI "urn:client:read" "")
    "URI with empty host (\"urn:client:read\") cannot be matched against constraints") "empty URI constraint still requires host"
  check (errorIs (PeerNames.matchURI "https://127.0.0.1/x" "")
    "URI with IP (\"https://127.0.0.1/x\") cannot be matched against constraints") "empty URI constraint still rejects IP"
  check ((← need (PeerNames.uriHostBytes "https://%ff.test/x")) == ByteArray.mk #[255,46,116,101,115,116]) "URI raw host bytes"
  check (PeerNames.domainValidBytes (ByteArray.mk (Array.replicate 63 255))) "domain syntax counts raw bytes"
  check (!PeerNames.domainValidBytes (ByteArray.mk (Array.replicate 64 255))) "domain raw label limit"
  check (PeerNames.quote "\x85\u2028α😀" == "\"\\u0085\\u2028α😀\"") "Unicode diagnostic quoting"
  check (PeerNames.quoteBytes (ByteArray.mk #[255,195,40]) == "\"\\xff\\xc3(\"") "malformed diagnostic quoting"
  let attr : NameAttribute := {
    oid := OID.commonName
    value := {
      tag := {tagClass := .universal, constructed := false, number := 20}
      contents := ByteArray.mk #[255]
      encoded := .empty
      offset := 0
      headerSize := 0}
    text := some "�"}
  check (attr.peerTextBytes == ByteArray.mk #[255]) "T61 identity retains raw bytes"
  let blank : Certificate := default
  let leaf := {blank with tbsCertificate := {blank.tbsCertificate with extensions :=
    {subjectAltName := some {critical := false, value := {dnsNames := #[], ipAddresses := #[], uris := #["HTTPS://example.test/a b"]}, encoded := .empty}}}}
  let constraint : RawExtension := {
    oid := {arcs := #[2,5,29,30]}
    critical := true
    valueDER := ByteArray.mk #[48,17,160,15,48,13,134,11] ++ ".other.test".toUTF8
    encoded := .empty}
  let issuer := {blank with tbsCertificate := {blank.tbsCertificate with extensions := {peerRaw := #[constraint]}}}
  check (errorIs (PeerTrust.Names.check issuer #[leaf])
    "x509: a root or intermediate certificate is not authorized to sign for this name: URI \"HTTPS://example.test/a b\" is not permitted by any constraint") "URI mismatch retains original SAN presentation"
  check (PeerNames.matchIP (ByteArray.mk #[192,0,2,5]) {address := ByteArray.mk #[192,0,2,0], mask := ByteArray.mk #[255,255,255,0]}) "IP mask acceptance"
  check (!PeerNames.matchIP (ByteArray.mk #[198,51,100,5]) {address := ByteArray.mk #[192,0,2,0], mask := ByteArray.mk #[255,255,255,0]}) "IP mask exclusion"
  check (PeerTrust.Names.ipString (ByteArray.mk #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) == "::1") "IPv6 compressed diagnostics"
  check (errorIs (PeerTrust.Names.checkOne 250000 "DNS name" "a" #["a"] #[] id (fun _ => .ok true)) "x509: unknown error") "constraint comparison bound"
  check ((← need (PeerTrust.Names.checkOne 249999 "DNS name" "a" #["a"] #[] id (fun _ => .ok true))) == 250000) "constraint exact comparison limit"

private def nameConstraints : IO Unit := do
  -- RFC 5280 §4.2.1.10 treats a bare URI/email host more narrowly than DNS.
  check (← need (PeerNames.matchDomain "sub.example.test" "example.test")) "DNS descendants"
  for (host, exact, descendant) in #[("EXAMPLE.test", true, false),
      ("a.example.test", false, true), ("b.a.example.test", false, true),
      ("badexample.test", false, false)] do
    let uri := s!"https://user@{host}:443/svc"
    let some mailbox := PeerNames.mailbox? s!"user@{host}" | throw (IO.userError "mailbox")
    for (constraint, expected) in #[("example.test", exact), (".example.test", descendant)] do
      check ((← need (PeerNames.matchURI uri constraint)) == expected) s!"URI {host} / {constraint}"
      check ((← need (PeerNames.matchEmail mailbox constraint)) == expected) s!"email {host} / {constraint}"

  -- A GeneralSubtree has one base and only the default minimum of zero.
  let subtree := fun (fields : ByteArray) =>
    let n := fields.size
    PeerNames.parseConstraints (ByteArray.mk #[48, UInt8.ofNat (n+7), 160, UInt8.ofNat (n+5),
      48, UInt8.ofNat (n+3), 130, 1, 97] ++ fields)
  check (subtree .empty).isOk "omitted minimum"
  check (subtree ⟨#[128,1,0]⟩).isOk "minimum zero"
  for fields in #[#[128,1,1], #[128,2,0,0], #[129,1,0], #[128,1,0,129,1,1], #[128,1,0,128,1,0]] do
    check (!(subtree ⟨fields⟩).isOk) "invalid minimum, maximum or duplicate field"

  let blank : Certificate := default
  let email : NameAttribute := {
    oid := {arcs := #[1,2,840,113549,1,9,1]}
    value := {
      tag := {tagClass := .universal, constructed := false, number := 22}
      contents := "user@sub.example.test".toUTF8
      encoded := .empty
      offset := 0
      headerSize := 0}
    text := some "user@sub.example.test"}
  let subject := {blank.tbsCertificate.subject with
    encoded := "rollover".toUTF8
    rdns := #[{attributes := #[email]}]}
  let rollover := {blank with tbsCertificate := {blank.tbsCertificate with subject, issuer := subject}}
  let intermediate := {rollover with tbsCertificate := {rollover.tbsCertificate with issuer := default}}
  let issuer := fun (permitted excluded : Array String) =>
    {blank with tbsCertificate := {blank.tbsCertificate with extensions :=
      {nameConstraints := some {
        permitted := {emails := permitted}, excluded := {emails := excluded}}}}}
  let exact := issuer #["example.test"] #[]
  check (!(NameConstraints.check (issuer #[""] #[]) #[rollover]).isOk) "strict empty email constraint"
  check (!(PeerTrust.Names.check exact #[rollover]).isOk) "self-issued leaf must satisfy DN email constraint"
  check (PeerTrust.Names.check (issuer #[".example.test"] #[]) #[rollover]).isOk "DN email subdomain"
  check (!(PeerTrust.Names.check (issuer #[] #[".example.test"]) #[rollover]).isOk) "excluded DN email"
  check (PeerTrust.Names.check exact #[blank, rollover]).isOk "self-issued intermediate exempt"
  check (!(PeerTrust.Names.check exact #[blank, intermediate]).isOk) "non-self-issued intermediate checked"

private def time : IO Unit := do
  check (PeerTrust.formatTime 0 == "1970-01-01T00:00:00Z") "epoch format"
  check (PeerTrust.formatTime (-1) == "1969-12-31T23:59:59Z") "negative fractional format"
  let utc (text : String) : DER.TLV := {tag := DER.Tag.utcTime, contents := text.toUTF8, encoded := .empty, offset := 0, headerSize := 0}
  let seconds ← need (Time.parsePeer (utc "260101123456Z"))
  let minutes ← need (Time.parsePeer (utc "2601011234Z"))
  let offset ← need (Time.parsePeer (utc "260101133456+0100"))
  check (seconds.unixSeconds == minutes.unixSeconds+56) "minute UTCTime compatibility"
  check (offset.unixSeconds == seconds.unixSeconds && offset.offsetSeconds == 3600) "numeric time zone preservation"
  check ((Time.parsePeer (utc "260101123460Z")).isOk == false) "leap second rejection"
  check ((Time.parsePeer (utc "260101123456.1Z")).isOk == false) "fractional roundtrip rejection"
  check ((Time.parsePeer (utc "260101123456+0000")).isOk == false) "noncanonical zero zone rejection"
  let old ← need (Time.parsePeer (utc "500101000000Z"))
  check (old.year == 1950) "source UTCTime pivot"

private def pssIssuer : IO Unit := do
  let root ← readCert (← resolveFixture "Test/Fixtures/Identity") "root"
  let pem ← IO.FS.readFile (← resolveFixture "Test/Fixtures/PKIX/pss-issuer.pem")
  let #[issuerDER, leafDER] ← need (PEM.decodeCertificates pem)
    | throw (IO.userError "expected a PSS issuer and leaf")
  let issuer ← need (Certificate.decodePeer issuerDER)
  let leaf ← need (Certificate.decodePeer leafDER)
  let spki := issuer.tbsCertificate.subjectPublicKeyInfo
  check (spki.algorithm.oid == OID.rsassaPss && (spki.key matches .rsa _))
    "peer decodes PSS-only CA key"
  let now := (← need (Time.ofComponents 2027 1 1 0 0 0)).unixSeconds * 1000000000
  let path ← need (PeerTrust.verify leaf #[issuer] #[root] now)
  check (path == #[leaf, issuer, root]) "signed path through PSS-only CA"

  -- This issuer ends its PSS parameters with an explicit salt length of 48.
  -- Check the leaf signature directly so the changed CA signature is irrelevant.
  let some params := spki.algorithm.parameters | throw (IO.userError "missing PSS restrictions")
  let salt := params.offset + params.encoded.size - 1
  check (issuerDER.get! salt == 48) "PSS issuer salt encoding"
  let stronger ← need (Certificate.decodePeer (issuerDER.set! salt 49))
  check (!(PeerTrust.checkIssuer leaf stronger).isOk) "PSS issuer enforces minimum salt"

private def trust (base : String) : IO Unit := do
  let root ← readCert base "valid-root"
  let intermediate ← readCert base "valid-intermediate"
  let leaf ← readCert base "valid-leaf"
  let now := (← need (Time.ofComponents 2026 7 19 0 0 0)).unixSeconds*1000000000
  let path ← need (PeerTrust.verify leaf #[intermediate] #[root] now)
  check (path.map (·.tbsCertificate.serialNumber) == #[0x5102,0x5101,0x5100]) "signed three-certificate path"
  let uriRoot ← readCert base "uri-empty-root"
  let uriLeaf ← readCert base "uri-raw-host-leaf"
  let uriPath ← need (PeerTrust.verify uriLeaf #[] #[uriRoot] now)
  check (uriPath.map (·.tbsCertificate.serialNumber) == #[0x5501,0x5500])
    "Go empty URI constraint permits percent-decoded non-UTF8 host in a signed path"
  let .error (.nameConstraints 0x5500 _) :=
      Chain.validate (now / 1000000000) uriLeaf #[] {anchors := #[uriRoot]} (purpose := .clientAuth)
    | throw (IO.userError "strict validation must reject the empty URI constraint")
  check (errorIs (PeerTrust.verify leaf #[intermediate] #[] now)
    "x509: certificate signed by unknown authority") "unknown authority exact error"
  let expired ← readCert base "expired-leaf"
  let expiredIntermediate ← readCert base "expired-intermediate"
  check (errorIs (PeerTrust.verify expired #[expiredIntermediate] #[root] now)
    "x509: certificate has expired or is not yet valid: current time 2026-07-19T00:00:00Z is after 2020-01-01T00:00:00Z") "issuer expiry exact error"
  let longLeaf ← readCert base "pathlen-leaf"
  let longIntermediate ← readCert base "pathlen-intermediate"
  let shortRoot ← readCert base "pathlen-root"
  check (errorIs (PeerTrust.verify longLeaf #[longIntermediate] #[shortRoot] now)
    "x509: too many intermediates for path length constraint") "root path length"
  let before := leaf.tbsCertificate.validity.notBefore.unixSeconds*1000000000
  let after := leaf.tbsCertificate.validity.notAfter.unixSeconds*1000000000
  check ((PeerTrust.verify leaf #[] #[leaf] before).isOk) "anchor leaf exact notBefore"
  check ((PeerTrust.verify leaf #[] #[leaf] after).isOk) "anchor leaf exact notAfter"
  check ((PeerTrust.verify leaf #[] #[leaf] (before-1)).isOk == false) "one nanosecond before validity"
  check ((PeerTrust.verify leaf #[] #[leaf] (after+1)).isOk == false) "one nanosecond after validity"
  let noSign := {leaf with tbsCertificate := {leaf.tbsCertificate with extensions :=
    {leaf.tbsCertificate.extensions with keyUsage := some {critical := true, value := {keyEncipherment := true}, encoded := .empty}}}}
  check ((PeerTrust.verify noSign #[intermediate] #[root] now).isOk) "normal trust ignores leaf digitalSignature usage"
  let wrongPurpose := {leaf with tbsCertificate := {leaf.tbsCertificate with extensions :=
    {leaf.tbsCertificate.extensions with extendedKeyUsage := some {critical := false, value := #[OID.serverAuth], encoded := .empty}}}}
  check (errorIs (PeerTrust.verify wrongPurpose #[intermediate] #[root] now)
    "x509: certificate specifies an incompatible key usage") "normal client EKU"
  for purposes in #[#[], #[OID.anyExtendedKeyUsage], #[OID.clientAuth], #[OID.serverAuth,OID.clientAuth]] do
    let allowed := {leaf with tbsCertificate := {leaf.tbsCertificate with extensions :=
      {leaf.tbsCertificate.extensions with extendedKeyUsage := some {critical := false, value := purposes, encoded := .empty}}}}
    check ((PeerTrust.verify allowed #[intermediate] #[root] now).isOk) "normal empty/Any/client EKU"
  let unknown : RawExtension := {oid := {arcs := #[1,2,3,4]}, critical := true, valueDER := .empty, encoded := .empty}
  let critical := {leaf with tbsCertificate := {leaf.tbsCertificate with extensions :=
    {leaf.tbsCertificate.extensions with unhandled := #[unknown]}}}
  check (errorIs (PeerTrust.verify critical #[] #[critical] (after+1)) "x509: unhandled critical extension") "critical extension precedes time"
  let crossSigned := {leaf with encoded := "different-certificate".toUTF8}
  let localLeaf ← need (Certificate.decode leaf.encoded)
  check (PeerTrust.alreadyInChain localLeaf #[leaf]) "both certificate decoders must preserve SAN identity"
  let withoutSAN := {leaf with tbsCertificate := {leaf.tbsCertificate with extensions :=
    {leaf.tbsCertificate.extensions with subjectAltName := none}}}
  check (PeerTrust.alreadyInChain leaf #[crossSigned]) "cross-signature identity"
  check (!PeerTrust.alreadyInChain leaf #[withoutSAN]) "SAN presence distinguishes otherwise identical subjects and keys"
  check (PeerTrust.alreadyInChain leaf #[withoutSAN,crossSigned]) "missing SAN must not hide a later SAN match"
  check (PeerTrust.alreadyInChain withoutSAN #[crossSigned,withoutSAN]) "extra SAN must not hide a later absent SAN"
  check (!(PeerTrust.alreadyInChain leaf #[intermediate])) "different identity is not a loop"

def main (args : List String) : IO Unit := do
  names
  nameConstraints
  time
  pssIssuer
  trust (args.headD (← resolveFixture "Test/Fixtures/Chain"))
  IO.println "PeerTrust: paths, receiving names, signatures, constraints, EKU and time gates passed"
