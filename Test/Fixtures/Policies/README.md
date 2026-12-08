# Pinned policy fixtures

These 27 public test certificates are copied byte-for-byte from Go 1.24.8
`src/crypto/x509/testdata/policy*.pem`, under the Go Authors' BSD-3-Clause
license retained at the repository root as `GO-LICENSE`. Go's
`TestPoliciesValid` identifies the original BoringSSL test corpus at revision
`264f4f7a958af6c4ccb04662e302a99dfa7c5b85`.

`PeerPoliciesTest` adapts the executable graph scenarios from that test and
parses the actual certificates through the receiving certificate parser.
Additional synthetic DER cases cover ignored qualifiers/trailing fields,
duplicate and malformed OIDs, arbitrary mapping bytes, and signed counters.
These are graph/parser fixtures, not current-time trust-chain fixtures.
