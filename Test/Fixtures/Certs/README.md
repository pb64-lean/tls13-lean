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
