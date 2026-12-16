# Public TLS test identities

These certificates and private keys are disposable public test data. They must
never be used to protect real data or identify a deployed service.

The P-256 identity uses the deliberately public private scalar `1`. The matching
`p256-sec1.key` and `p256-pkcs8.key` encode the same key; `p256-mismatch.key` uses
scalar `2`. The certificate is self-signed for `localhost` and `127.0.0.1`, with
digital-signature key usage and server-authentication extended key usage.

The original `//Test:tls_fixture_test` generator used `--generate-p256` and
Nix-pinned OpenSSL 3.3.3. This repository ships the generated files.
`bazel test //Test:tls_signing_test` loads `p256.crt` and exercises P-256
signing in handshakes using the fixed private scalar `1` and nonce `2`.
The test does not read the private key files.

The generator independently encodes the minimal SEC1 input, asks OpenSSL to
derive/export the full public/private key and PKCS#8 container, and asks OpenSSL
to sign the certificate. Ordinary tests consume these committed files and never
regenerate them. Certificate validity and its signature are fixed artifact
bytes after generation; a fresh invocation changes the issuance time and
signature, so it is an explicit maintenance action.

The existing Ed25519 identities and their provenance are unchanged.

`signature-schemes.pem` starts with three leaves for the same disposable P-256
key, followed by their RSA intermediate and Ed25519 trust anchor. OpenSSL
3.6.1 issued the intermediate (serial 8100) for `RSA/rsa2048-pkcs1.key` under
`Identity/root.pem`. The intermediate issued the leaves for `p256-sec1.key`
using PKCS#1 v1.5 with SHA-256 (8101), legacy PKCS#1 v1.5 with SHA-1 (8102),
and RSA-PSS with SHA-256 and digest-sized salt (8103). Both TLS roles can
use the leaf keys. Tests exercise the SHA-1 offer restriction independently
of PKIX verification, which still rejects SHA-1.

The next three entries are two alternative certificates for the same RSA
intermediate, followed by their self-signed P-384 root (serial 8104,
`ECDSA/p384-sec1.key`). OpenSSL 3.6.1 issued them with ECDSA/SHA-256 (8105)
and ECDSA/SHA-384 (8106). Both paths validate the first leaf in the bundle.
Only the second issuer signature matches a TLS 1.3 curve and hash pair.

The final entry (8107) is a self-signed P-256 CA made with OpenSSL 3.6.1
and `p256-mismatch.key`. It shares the subject name of 8104 to test CA
rollover. Its key cannot verify the signature on 8105.
