module

public import TLS13.X509

public section

/-!
OpenSSL chain fixtures and pure path-validation policy tests.
-/

open TLS13.X509

private def resolveFixture (path : String) : IO String := do
  if ← System.FilePath.pathExists path then pure path
  else pure ("../tls13-lean+/" ++ path)

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError s!"{label}: assertion failed")

private def readCertificate (name : String) : IO Certificate := do
  let path := (← resolveFixture s!"Test/Fixtures/Chain/{name}.pem")
  let text ← IO.FS.readFile path
  match Certificate.decodePEM text with
  | .ok certificates =>
    if certificates.size != 1 then
      throw (IO.userError s!"{path}: expected exactly one certificate")
    pure certificates[0]!
  | .error error =>
    throw (IO.userError s!"{path}: {error}")

private def expectVerified
    (label : String) (result : Except Chain.Failure Chain.VerifiedChain) :
    IO Chain.VerifiedChain :=
  match result with
  | .ok verified => pure verified
  | .error failure =>
    throw (IO.userError s!"{label}: unexpected failure: {failure}")

private def expectFailure
    (label : String) (result : Except Chain.Failure Chain.VerifiedChain)
    (expected : Chain.Failure) : IO Unit :=
  match result with
  | .error actual =>
    check label (actual == expected)
  | .ok _ =>
    throw (IO.userError s!"{label}: invalid chain was accepted")

private def atTestTime : IO Int := do
  match Time.ofComponents 2026 7 19 0 0 0 with
  | .ok timestamp => pure timestamp.unixSeconds
  | .error error => throw (IO.userError s!"test timestamp: {error}")

private def flippedMiddle (bytes : ByteArray) : ByteArray :=
  bytes.set! (bytes.size / 2) (bytes.get! (bytes.size / 2) ^^^ 0x01)

private def withKeyCertSign
    (certificate : Certificate) (enabled : Bool) : Certificate :=
  match certificate.tbsCertificate.extensions.keyUsage with
  | none => certificate
  | some usage =>
    let extensions := {
      certificate.tbsCertificate.extensions with
      keyUsage := some {
        usage with value := { usage.value with keyCertSign := enabled }
      }
    }
    { certificate with
      tbsCertificate := { certificate.tbsCertificate with extensions } }

private def withDigitalSignature
    (certificate : Certificate) (enabled : Bool) : Certificate :=
  match certificate.tbsCertificate.extensions.keyUsage with
  | none => certificate
  | some usage =>
    let extensions := {
      certificate.tbsCertificate.extensions with
      keyUsage := some {
        usage with value := { usage.value with digitalSignature := enabled }
      }
    }
    { certificate with
      tbsCertificate := { certificate.tbsCertificate with extensions } }

private def withPathLen
    (certificate : Certificate) (pathLen : Option Nat) : Certificate :=
  match certificate.tbsCertificate.extensions.basicConstraints with
  | none => certificate
  | some constraints =>
    let extensions := {
      certificate.tbsCertificate.extensions with
      basicConstraints := some {
        constraints with
        value := { constraints.value with pathLenConstraint := pathLen }
      }
    }
    { certificate with
      tbsCertificate := { certificate.tbsCertificate with extensions } }

private def withCriticalUnknown (certificate : Certificate) : Certificate :=
  let unknown : RawExtension := {
    oid := { arcs := #[1, 3, 6, 1, 4, 1, 55555, 5] }
    critical := true
    valueDER := ByteArray.mk #[0x05, 0x00]
    encoded := ByteArray.empty
  }
  let extensions := {
    certificate.tbsCertificate.extensions with
    unhandled := certificate.tbsCertificate.extensions.unhandled.push unknown
  }
  { certificate with
    tbsCertificate := { certificate.tbsCertificate with extensions } }

private def withSubject
    (certificate : Certificate) (subject : Name) : Certificate :=
  { certificate with
    tbsCertificate := { certificate.tbsCertificate with subject } }

private def testTrustStorePEM (validRoot pathLenRoot : Certificate) :
    IO Unit := do
  let first ← IO.FS.readFile (← resolveFixture "Test/Fixtures/Chain/valid-root.pem")
  let second ← IO.FS.readFile (← resolveFixture "Test/Fixtures/Chain/pathlen-root.pem")
  let store ←
    match Chain.TrustStore.decodePEM (first ++ "\n" ++ second) with
    | .ok store => pure store
    | .error error =>
      throw (IO.userError s!"trust bundle: unexpected error: {error}")
  check "multi-anchor PEM count" (store.anchors.size == 2)
  check "multi-anchor PEM order"
    (store.anchors[0]!.encoded == validRoot.encoded &&
      store.anchors[1]!.encoded == pathLenRoot.encoded)
  let beginKey := "-----BEGIN PRIVATE KEY-----\n"
  let endKey := "-----END PRIVATE KEY-----\n"
  let endCert := "-----END CERTIFICATE-----\n"
  let nested := beginKey ++ first ++ "\n" ++ endKey
  let .ok (mixed, diagnostics) := Chain.TrustStore.decodePEMResilient
      (beginKey ++ "AA==\n" ++ endKey ++ second)
    | throw (IO.userError "failed to load a mixed trust bundle")
  check "ignore unrelated top-level armor" (mixed.anchors == #[pathLenRoot] && diagnostics.isEmpty)
  check "nested certificate alone cannot supply an anchor"
    (!(Chain.TrustStore.decodePEMResilient nested).isOk)
  check "a missing footer cannot promote the next certificate"
    (!(Chain.TrustStore.decodePEMResilient ("-----BEGIN CERTIFICATE-----\n" ++ first)).isOk)
  for (bad, reason) in [
      (nested, "nested PEM BEGIN CERTIFICATE"),
      ("  " ++ nested, "malformed PEM BEGIN"),
      (beginKey ++ endCert ++ first ++ "\n" ++ endKey, "does not match BEGIN label PRIVATE KEY"),
      (endCert, "without a matching BEGIN"),
      ("-----END CERTIFICATE----\n", "malformed PEM END")] do
    let bundle := bad ++ second
    check s!"strict trust bundle rejects {reason}" (!(Chain.TrustStore.decodePEM bundle).isOk)
    let .ok (recovered, diagnostics) := Chain.TrustStore.decodePEMResilient bundle
      | throw (IO.userError s!"failed to recover after {reason}")
    check s!"resilient trust bundle reports {reason}" (diagnostics.any (·.contains reason))
    check s!"only top-level anchor after {reason}" (recovered.anchors == #[pathLenRoot])
  match Chain.TrustStore.decodePEM "not a certificate" with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "empty trust bundle was accepted")

private def testValidPath
    (now : Int) (leaf intermediate root : Certificate) : IO Unit := do
  let trust : Chain.TrustStore := { anchors := #[root] }
  let verified ← expectVerified "valid three-certificate chain"
    (Chain.validate now leaf #[intermediate] trust)
  check "verified leaf retained" (verified.leaf.encoded == leaf.encoded)
  check "verified anchor retained" (verified.anchor.encoded == root.encoded)
  check "leaf-to-anchor path length" (verified.path.size == 3)
  check "leaf-to-anchor path order"
    (verified.path[0]!.encoded == leaf.encoded &&
      verified.path[1]!.encoded == intermediate.encoded &&
      verified.path[2]!.encoded == root.encoded)
  check "leaf issuer raw DER matches intermediate subject"
    (leaf.tbsCertificate.issuer.encoded ==
      intermediate.tbsCertificate.subject.encoded)
  check "intermediate issuer raw DER matches root subject"
    (intermediate.tbsCertificate.issuer.encoded ==
      root.tbsCertificate.subject.encoded)

  let sentRoot ← expectVerified "server-presented trusted root"
    (Chain.validate now leaf #[intermediate, root] trust)
  check "presented root terminates at exact store anchor"
    (sentRoot.anchor.encoded == root.encoded && sentRoot.path.size == 3)

  -- Validity endpoints are inclusive.
  let _ ← expectVerified "notBefore boundary"
    (Chain.validate leaf.tbsCertificate.validity.notBefore.unixSeconds
      leaf #[intermediate] trust)
  let _ ← expectVerified "notAfter boundary"
    (Chain.validate leaf.tbsCertificate.validity.notAfter.unixSeconds
      leaf #[intermediate] trust)

  -- A self-signed certificate terminates only when the exact certificate is
  -- an anchor. Its self-signature is not treated as another path link.
  let signingRoot := withDigitalSignature root true
  let direct ← expectVerified "direct self-signed TLS target anchor"
    (Chain.validate now signingRoot #[] { anchors := #[signingRoot] })
  check "direct anchor path" (direct.path.size == 1)
  expectFailure "self-signed target KeyUsage lacks digitalSignature"
    (Chain.validate now root #[] trust)
    (.leafDigitalSignatureMissing root.tbsCertificate.serialNumber)
  expectFailure "untrusted self-signed TLS target"
    (Chain.validate now signingRoot #[] { anchors := #[] })
    (.unknownIssuer signingRoot.tbsCertificate.serialNumber)

private def testBacktracking
    (now : Int) (leaf intermediate root wrongIssuer : Certificate) : IO Unit := do
  let trust : Chain.TrustStore := { anchors := #[root] }
  let sameNameWrongKey := withSubject wrongIssuer intermediate.tbsCertificate.subject
  -- Matching key identifiers give the actual issuer priority even with a
  -- budget just sufficient for the two successful signature checks.
  let _ ← expectVerified "AKI prioritizes the matching SKI"
    (Chain.validate now leaf #[sameNameWrongKey, intermediate] trust 10 2)
  let changeId := fun (cert : Certificate) id =>
    let extensions := {cert.tbsCertificate.extensions with subjectKeyIdentifier := id}
    {cert with tbsCertificate := {cert.tbsCertificate with extensions}}
  let wrongHint := changeId intermediate wrongIssuer.tbsCertificate.extensions.subjectKeyIdentifier
  let _ ← expectVerified "key identifiers are hints" (Chain.validate now leaf #[wrongHint] trust)
  let misleading := changeId sameNameWrongKey intermediate.tbsCertificate.extensions.subjectKeyIdentifier
  let verified ← expectVerified "same-name issuer backtracking"
    (Chain.validate now leaf #[misleading, intermediate] trust)
  check "backtracking chose valid intermediate" (verified.path[1]!.encoded == intermediate.encoded)

private def testFailures
    (now : Int)
    (validLeaf validIntermediate validRoot : Certificate)
    (notCALeaf notCAIntermediate : Certificate)
    (expiredLeaf expiredIntermediate : Certificate)
    (pathLenLeaf pathLenIntermediate pathLenRoot : Certificate) : IO Unit := do
  expectFailure "unknown root"
    (Chain.validate now validLeaf #[validIntermediate] { anchors := #[] })
    (.unknownIssuer validIntermediate.tbsCertificate.serialNumber)

  expectFailure "intermediate is not a CA"
    (Chain.validate now notCALeaf #[notCAIntermediate]
      { anchors := #[validRoot] })
    (.notCA notCAIntermediate.tbsCertificate.serialNumber)

  expectFailure "expired intermediate"
    (Chain.validate now expiredLeaf #[expiredIntermediate]
      { anchors := #[validRoot] })
    (.expired expiredIntermediate.tbsCertificate.serialNumber
      expiredIntermediate.tbsCertificate.validity.notAfter.unixSeconds now)

  expectFailure "root pathLenConstraint"
    (Chain.validate now pathLenLeaf #[pathLenIntermediate]
      { anchors := #[pathLenRoot] })
    (.pathLenExceeded pathLenRoot.tbsCertificate.serialNumber 0 1)

  let badSignature := {
    validLeaf with signature := flippedMiddle validLeaf.signature
  }
  expectFailure "bad leaf signature"
    (Chain.validate now badSignature #[validIntermediate]
      { anchors := #[validRoot] })
    (.badSignature validLeaf.tbsCertificate.serialNumber
      validIntermediate.tbsCertificate.serialNumber)

  let noCertificateSigning := withKeyCertSign validIntermediate false
  expectFailure "issuer KeyUsage lacks keyCertSign"
    (Chain.validate now validLeaf #[noCertificateSigning]
      { anchors := #[validRoot] })
    (.keyCertSignMissing validIntermediate.tbsCertificate.serialNumber)

  let noDigitalSignature := withDigitalSignature validLeaf false
  expectFailure "leaf KeyUsage lacks digitalSignature"
    (Chain.validate now noDigitalSignature #[validIntermediate]
      { anchors := #[validRoot] })
    (.leafDigitalSignatureMissing validLeaf.tbsCertificate.serialNumber)

  let rootWithoutCertificateSigning := withKeyCertSign validRoot false
  expectFailure "anchor KeyUsage lacks keyCertSign"
    (Chain.validate now validLeaf #[validIntermediate]
      { anchors := #[rootWithoutCertificateSigning] })
    (.keyCertSignMissing validRoot.tbsCertificate.serialNumber)

  let unknownCritical := withCriticalUnknown validLeaf
  expectFailure "unhandled critical extension"
    (Chain.validate now unknownCritical #[validIntermediate]
      { anchors := #[validRoot] })
    (.unhandledCriticalExtension validLeaf.tbsCertificate.serialNumber
      { arcs := #[1, 3, 6, 1, 4, 1, 55555, 5] })

  let criticalAnchor := withCriticalUnknown validRoot
  expectFailure "unhandled critical extension on anchor"
    (Chain.validate now validLeaf #[validIntermediate]
      { anchors := #[criticalAnchor] })
    (.unhandledCriticalExtension validRoot.tbsCertificate.serialNumber
      { arcs := #[1, 3, 6, 1, 4, 1, 55555, 5] })

  expectFailure "not-yet-valid leaf"
    (Chain.validate
      (validLeaf.tbsCertificate.validity.notBefore.unixSeconds - 1)
      validLeaf #[validIntermediate] { anchors := #[validRoot] })
    (.notYetValid validLeaf.tbsCertificate.serialNumber
      validLeaf.tbsCertificate.validity.notBefore.unixSeconds
      (validLeaf.tbsCertificate.validity.notBefore.unixSeconds - 1))

  expectFailure "maximum path depth"
    (Chain.validate now validLeaf #[validIntermediate]
      { anchors := #[validRoot] } 2)
    (.maximumDepthExceeded 2)

  let sameNameWrongKey :=
    withSubject notCAIntermediate validIntermediate.tbsCertificate.subject
  expectFailure "global issuer-attempt limit"
    (Chain.validate now validLeaf #[sameNameWrongKey, validIntermediate]
      { anchors := #[validRoot] } Chain.defaultMaximumDepth 1)
    (.maximumIssuerAttemptsExceeded 1)

  -- One intermediate is allowed at pathLen=1; the intermediate's own
  -- pathLen=0 also correctly permits an end-entity leaf.
  let _ ← expectVerified "pathLen inclusive allowance"
    (Chain.validate now validLeaf #[validIntermediate]
      { anchors := #[withPathLen validRoot (some 1)] })

private def get (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError error)

/-- The same signed paths must have the same constraints whether a caller
used the strict decoder, the peer decoder, or any combination of both. -/
private def testPKIX (now : Int) : IO Unit := do
  let path ← resolveFixture "Test/Fixtures/PKIX/paths.pem"
  let bundle ← get (PEM.decodeCertificates (← IO.FS.readFile path))
  let mut strict := #[]
  let mut peer := #[]
  let serials := Array.range' 1 37
  check "complete PKIX fixture set" (bundle.size == serials.size)
  for (der, serial) in bundle.zip serials do
    if #[6,7,36,37].contains serial then
      check s!"invalid GeneralSubtree distance or URI host on CA {serial}"
        (!(Certificate.decode der).isOk && !(Certificate.decodePeer der).isOk)
      continue
    let a ← get (Certificate.decode der)
    let b ← get (Certificate.decodePeer der)
    check "fixture serial" (a.tbsCertificate.serialNumber == serial && b.tbsCertificate.serialNumber == serial)
    let x := a.tbsCertificate.extensions
    let y := b.tbsCertificate.extensions
    check s!"extension consistency on {serial}" (x.nameConstraints == y.nameConstraints &&
      x.policies == y.policies && x.peerRaw == y.peerRaw && x.subjectAltName == y.subjectAltName &&
      x.subjectKeyIdentifier == y.subjectKeyIdentifier && x.authorityKeyIdentifier == y.authorityKeyIdentifier &&
      x.unhandled.isEmpty && y.unhandled.isEmpty)
    strict := strict.push a
    peer := peer.push b
  let cert := fun (certs : Array Certificate) (serial : Nat) =>
    (certs.find? (fun c => c.tbsCertificate.serialNumber == serial)).get!
  let s := cert strict
  check "wildcard SAN fixture" ((s 27).tbsCertificate.extensions.subjectAltName.any
    (fun san => san.value.dnsNames == #["*.example.test"]))
  for excluded in #["example.test", ".example.test", "test", "DENY.Example.Test",
      ".deny.example.test", "deep.deny.example.test"] do
    check s!"wildcard overlaps {excluded}" (← get (PeerNames.overlapsExcludedDNS "*.example.test" excluded))
  check "DNS suffix comparison respects label boundaries"
    (!(← get (PeerNames.overlapsExcludedDNS "*.example.test" "badexample.test")))
  for (serial, uri) in #[(28, "//svc.example.test/test"), (29, "https://bad!.example.test/")] do
    check s!"URI SAN fixture {serial}" ((s serial).tbsCertificate.extensions.subjectAltName.any
      (fun san => san.value.uris == #[uri]))
    check s!"strict URI matching rejects {uri}" (!(PeerNames.matchURI uri ".example.test").isOk)
  for constraint in #["https://example.test", "example.test:443", "bad!.test",
      ".-bad.test", ".bad-.test", ".127.0.0.1"] do
    check s!"malformed URI subtree {constraint}"
      (!(PeerNames.matchURI "https://example.test/" constraint).isOk)
  let issuer := (s 3).tbsCertificate.extensions
  check "critical policy and constraint inputs retained"
    (issuer.nameConstraints.isSome && issuer.policies.requireExplicit == some 0 &&
      issuer.policies.policies.size == 1 && issuer.subjectKeyIdentifier.isSome &&
      issuer.authorityKeyIdentifier == (s 1).tbsCertificate.extensions.subjectKeyIdentifier)
  for leaves in [strict, peer] do
    for issuers in [strict, peer] do
      for roots in [strict, peer] do
        let validate := fun leaf intermediate =>
          Chain.validate now (cert leaves leaf) #[cert issuers intermediate] { anchors := #[cert roots 1] }
        let _ ← expectVerified "all four permitted SAN types" (validate 10 3)
        -- DNS, IP, email and URI outside permitted ranges, then excluded
        -- ranges, hostless/IP URI and the subject emailAddress fallback.
        -- CA 3 excludes deny.example.test. CA 35 permits only one host.
        -- Neither can authorize *.example.test. CA 5 requires an absolute
        -- URI with a DNS host beneath example.test.
        for (leaf, intermediate) in [(11,3), (12,3), (13,3), (14,3), (15,3), (16,3),
            (17,3), (18,5), (19,5), (20,5), (19,9), (21,3), (22,3), (26,3),
            (27,3), (27,35), (28,5), (29,5)] do
          match validate leaf intermediate with
          | .error (.nameConstraints serial _) => check "correct denying CA" (serial == intermediate)
          | .error error => throw (IO.userError s!"unexpected error on leaf {leaf}: {error}")
          | .ok _ => throw (IO.userError s!"leaf {leaf} escaped constraints of CA {intermediate}")
        let _ ← expectVerified "leading-dot email" (validate 13 5)
        let _ ← expectVerified "leading-dot URI" (validate 14 5)
        let _ ← expectVerified "exact URI exclusion allows a subdomain" (validate 14 9)
        let _ ← expectVerified "wildcard permitted below .example.test with unrelated other.test exclusion"
          (validate 27 34)
        expectFailure "disjoint policies" (validate 23 3) .invalidPolicies
        expectFailure "required policy absent" (validate 25 3) .invalidPolicies
        let _ ← expectVerified "critical policy mapping" (validate 23 8)
        expectFailure "inhibited anyPolicy" (validate 24 8) .invalidPolicies
  let roots : Chain.TrustStore := { anchors := #[s 1, s 2] }
  expectFailure "unsuitable cross-signing EKU" (Chain.validate now (s 10) #[s 4] roots)
    (.purposeNotPermitted 4 .serverAuth)
  for (leaf, first, second) in [(10,4,3), (23,3,8), (14,3,5)] do
    let verified ← expectVerified "backtrack after EKU, policy or name mismatch"
      (Chain.validate now (s leaf) #[s first, s second] roots)
    check "second issuer selected" (verified.path == #[s leaf, s second, s 1])
  let rollover := fun leaf => Chain.validate now (s leaf) #[s 31] { anchors := #[s 30] }
  let verified ← expectVerified "rollover under pathLen zero and outside DNS constraints" (rollover 32)
  check "rollover was required" (verified.path == #[s 32, s 31, s 30])
  let .error (.nameConstraints 30 _) := rollover 33
    | throw (IO.userError "self-issued leaf escaped constraints")

def main : IO Unit := do
  let now ← atTestTime
  let validLeaf ← readCertificate "valid-leaf"
  let validIntermediate ← readCertificate "valid-intermediate"
  let validRoot ← readCertificate "valid-root"
  let notCALeaf ← readCertificate "not-ca-leaf"
  let notCAIntermediate ← readCertificate "not-ca-intermediate"
  let expiredLeaf ← readCertificate "expired-leaf"
  let expiredIntermediate ← readCertificate "expired-intermediate"
  let pathLenLeaf ← readCertificate "pathlen-leaf"
  let pathLenIntermediate ← readCertificate "pathlen-intermediate"
  let pathLenRoot ← readCertificate "pathlen-root"

  testPKIX now
  testTrustStorePEM validRoot pathLenRoot
  testValidPath now validLeaf validIntermediate validRoot
  testBacktracking now validLeaf validIntermediate validRoot notCAIntermediate
  testFailures now
    validLeaf validIntermediate validRoot
    notCALeaf notCAIntermediate
    expiredLeaf expiredIntermediate
    pathLenLeaf pathLenIntermediate pathLenRoot
  IO.println "all X.509 chain-validation assertions passed"
