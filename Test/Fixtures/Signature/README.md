# Signature-verification fixtures

The RSA-PSS certificate is a stable OpenSSL 3.6.2 known-answer vector. Its
SubjectPublicKeyInfo uses `rsaEncryption`; its self-signature uses
RSASSA-PSS with SHA-256, MGF1-SHA256, a 32-byte salt, and trailer field 1.

The RSA PKCS#1 v1.5, P-256 ECDSA, and Ed25519 positive vectors use the
OpenSSL self-signatures in `../X509/rsa2048.pem`,
`../X509/p256.pem`, and `../X509/ed25519.pem`. Tests verify each signature over
the byte-exact retained TBSCertificate, so the fixture's signed message is
stable and no test private key is required.

The following procedure describes the committed certificate. Key generation
and the PSS salt are intentionally random, so the committed PEM—not a rerun—is
the byte-exact vector. The private key is not retained.

```sh
umask 077
T="$(mktemp -d)"

openssl genpkey -algorithm RSA \
  -pkeyopt rsa_keygen_bits:2048 \
  -pkeyopt rsa_keygen_pubexp:65537 \
  -out "$T/rsa.key"

openssl req -new -x509 -config /dev/null \
  -key "$T/rsa.key" \
  -out Test/Fixtures/Signature/rsa-pss.pem \
  -subj "/CN=m3-rsa-pss.example.test" \
  -set_serial 0x3004 \
  -not_before 240101000000Z \
  -not_after 20550101000000Z \
  -sha256 \
  -sigopt rsa_padding_mode:pss \
  -sigopt rsa_pss_saltlen:32 \
  -sigopt rsa_mgf1_md:sha256 \
  -addext "basicConstraints=critical,CA:FALSE" \
  -addext "keyUsage=digitalSignature"

openssl verify -check_ss_sig \
  -CAfile Test/Fixtures/Signature/rsa-pss.pem \
  Test/Fixtures/Signature/rsa-pss.pem

rm -rf "$T"
```

The Ed25519 test also includes RFC 8032 section 7.1 test vector 1 (empty
message), transcribed directly into the Lean test. Malformed RSA encodings are
tested at the EMSA boundary so individual padding, DigestInfo, PSS mask, salt,
and trailer failures are exercised deterministically.

## SHA-2 chain and trust bundle vectors

Run `regenerate-sha2.sh` with OpenSSL 3.6 and Python 3 to regenerate the three
additional PEM files. The script discards all private keys. The RSA-2048 CA
has a 160-bit serial and a long Common Name. It issues six Ed25519 leaves
in this order, each independently verified by OpenSSL.

| Serial | Issuer signature | Expected TLS chain result |
| --- | --- | --- |
| 1 | PKCS#1 v1.5 SHA-384 | Accept |
| 2 | PKCS#1 v1.5 SHA-512 | Accept |
| 3 | PSS SHA-384, MGF1 SHA-384, 48-byte salt | Accept |
| 4 | PSS SHA-512, MGF1 SHA-512, 64-byte salt | Accept |
| 5 | PSS SHA-384, MGF1 SHA-384, 47-byte salt | Reject |
| 6 | PSS SHA-512, MGF1 SHA-384, 64-byte salt | Reject |

The separate Ed448 anchor exercises diagnostics and recovery in mixed bundles.
