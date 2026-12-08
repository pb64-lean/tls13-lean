# Disposable public ECDSA identities

Every private key here is public test data. These keys must never identify a
real deployment. The P-384 and P-521 identities use scalar 1; the mismatch keys
use scalar 2. The explicit Lean generator invokes Nix-pinned OpenSSL to export
SEC1/PKCS8 keys and issue self-signed localhost certificates. The additional
`p256-vector-sec1.key` contains public scalar 1 for signature-vector coverage.
All nine combinations of P-256/P-384/P-521 and SHA256/SHA384/SHA512 sign the fixed
public message in `ecdsa-message.bin`; files are named `p384-sha256.sig`, etc.
These generic ECDSA vectors test hash/curve independence and do not broaden the
TLS 1.3 CertificateVerify scheme rules.

Generation is an explicit maintenance operation. Ordinary tests consume the
committed bytes and independently verify signatures and key correspondence.
For a deliberate regeneration:

```sh
nix-shell --run 'bazel run //lean/Test:tls_ecdsa_generate --lockfile_mode=error -- "$PWD/lean/Test/tls-ecdsa-certs"'
```

The `--generate-vectors` mode preserves keys and certificates while refreshing
only the committed signatures. OpenSSL chooses each signature's nonce; the
committed DER signature bytes are the independent oracle, not a deterministic
nonce assumption.

The P-224 prerequisite fixtures use the same public scalar-1/scalar-2
convention. They are generated separately, without rewriting the older curve
fixtures:

```sh
nix-shell --run 'bazel run //lean/Test:tls_p224_generate --lockfile_mode=error -- "$PWD/lean/Test/tls-ecdsa-certs"'
```

`TLSP224Fixtures.lean` invokes pinned OpenSSL 3.5.9 to export both SEC1 and
PKCS#8 keys, issue the SHA256 self-signed localhost certificate with serial
20224, and sign the exact UTF-8 message `ECDSA P-224 independent TLS 1.2 verifier vector`
without a newline. The four signatures use SHA1/SHA256/SHA384/SHA512 and test
TLS 1.2's independence between ECDSA curve and hash. P-224 remains unsupported
as a TLS 1.3 server signing identity and is not an added ECDHE exchange group.
Certificate dates and signing nonces are generated; the committed bytes are
frozen test inputs. The ordinary fixture test verifies them with the pinned
independent CLI, including wrong-key/hash and tampered-signature controls.

Frozen P-224 SHA256 checksums:

```text
f242f6e57503aa612e5cd87475c21d6fd83b87b3391279fedb4b6c93d3751a8f  p224.crt
85786789a00195aa4d8878bbee596ad8d9584f53bbf690bbc4b4fd6e89fc412b  p224-sec1.key
d7a58de38436f2248b1ca975f145fc07ddf0ccf510662776f9204571d813db81  p224-pkcs8.key
ccf5a91bd43e844c67306dbca369fa32204369d5e0d94b69759f149e6a0d35d6  p224-mismatch-sec1.key
e0bcc6ac827c2660432713856f4cce25a758f5f838e517f2f80212fd6914dc82  p224-mismatch-pkcs8.key
f11cbc1907ee7dec1064f4826c748384bc4bb0ee3ddb6911678ef7ff95f0d6b4  p224-message.bin
f16e479d2410fb671ef0a14b11031304e88d67c1a9a29616b7598044d0541aea  p224-sha1.sig
63f4bb44b743fb7aff0b1174ee7ba7c54a6b35c7150134485dec03504187b633  p224-sha256.sig
4b1e83912082c2b95115124ea4014cbe6818873f29cfc5b7122eea38cc39f2cb  p224-sha384.sig
b6e228567b02139e20a2b0d8584642e62a5e16222476b2794d2248a50994441a  p224-sha512.sig
```
