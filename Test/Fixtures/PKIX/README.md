# PKIX and mutual TLS fixtures

Run `python3 Test/Fixtures/PKIX/regenerate.py` from the repository root with
OpenSSL 3.6. The script reuses public test keys from `Identity`, `ECDSA` and
`RSA` and sets fixed certificate dates. Reissue these fixtures after replacing
any of those keys. Never deploy the test keys.

`X509ChainTest.lean` decodes `paths.pem` with both certificate parsers. The
serial numbers identify the certificates in test failures.

| Serials | Role |
| --- | --- |
| 1–2 | Independent anchors for cross-signed paths |
| 3–5 | Same issuer key with different name, purpose and policy restrictions |
| 6–7 | Invalid GeneralSubtree minimum and maximum |
| 8–9 | Policy mapping with inhibited anyPolicy, and exact URI exclusion |
| 10–22 | DNS, IP, mailbox and URI names inside and outside the subtrees |
| 23–26 | Alternate, wildcard and missing policies, then subject email without SAN |
| 27–29 | Wildcard DNS SAN, scheme-relative URI and URI with an invalid DNS host |
| 30–33 | Path length zero, self-issued key rollover, ordinary and self-issued targets |
| 34–35 | Alternate issuers allowing the wildcard or permitting only a single host |
| 36–37 | Invalid URI subtrees containing a full URL or a port |

`WorkloadIdentityTest.lean` and the OpenSSL server gate use `clients.pem`.
The certificates have both endpoint EKUs and a `localhost` SAN. They chain
to `Identity/root.pem`. Keep the order stable for the loopback script.

| PEM positions | Serials | Leaf keys |
| --- | --- | --- |
| 1–3 | 40–42 | ECDSA P-256, P-384 and P-521 |
| 4 | 43 | RSA-2048 with rsaEncryption SPKI |
| 5–7 | 44–46 | Same RSA key restricted to PSS with SHA-256, SHA-384 or SHA-512 |

`PeerTrustTest.lean` uses `pss-issuer.pem`. Serial 47 is a SHA-384 PSS-only
CA under `Identity/root.pem`. Serial 48 is a client certificate issued with
the corresponding RSA key and a 48-byte PSS salt. OpenSSL chooses a new salt
on each regeneration. The temporary RSAE issuer (serial 49) has the same
subject and key and is omitted from the bundle.
