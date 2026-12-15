# Workload identity

Use `Tls.Client.Config.peerAuth` to authenticate a server. To require mutual
TLS, also set `Tls.Client.Config.identity` and `Tls.Server.Config.clientAuth`.
Once the handshake completes, use `state.verifiedPeerChain?` for authorization.
With `Tls.IO`, pass a `peerAuth` policy to `connect` and a server identity
and optional `clientAuth` policy to the `accept` resolver. Both connection
handles expose `conn.verifiedPeerChain?`. The runtime gives a single owner
exclusive use of the transport. All handle copies share that owner's state.

`Tls.IO.connect` takes client credentials in `ClientOptions.identity`.
`Tls.IO.accept` passes the first ClientHello to the resolver. Use
`hello.serverName` and `hello.alpnProtocolBytes` to choose a server identity,
client trust store and ticket keys together. Treat these routing hints as
unauthenticated. The default server profile is `Tls.CompatProfile.strict`
(RFC 9846). The opt-in `Tls.CompatProfile.go124` relaxes specific wire checks
and leaves SAN-only hostname verification in place.

## Credentials and rotation

`Tls.Identity.create chain seed purpose now requireExplicitPurpose` takes a
32-byte Ed25519 seed. For any supported signing family, use
`Tls.Identity.createWithKey chain signingKey purpose now requireExplicitPurpose`.
The key type is `Tls.Signing.Key`. The chain is a leaf-first array of DER
certificates, limited to ten certificates and 1 MiB in total. Every certificate
in a TLS certificate list must be X.509v3
([RFC 9846 §4.5.1.2](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.1.2)).
This applies to both roles and to request-only authentication. The standalone
X.509 decoder continues to accept v1 and v2 certificates. The wire limit
counts the entire Certificate body, including length fields and extensions.
The client accepts up to 16 entries and 1 MiB. A server using `clientAuth`
applies `maximumCertificates` and `maximumCertificateBytes`, with a hard
ceiling of 1 MiB. Request-only mode retains a 256 KiB body limit.

Load unencrypted keys with `TLS13.X509.PrivateKey.decodePEM` or `decodeDER`.
Both return `Except String TLS13.X509.PrivateKey`. Import `Tls.Identity` to
convert a decoded key using `key.toSigningKey`. PKCS#8 accepts Ed25519,
P-256, P-384, P-521, RSA and RSA-PSS. SEC1 accepts the same three NIST
curves. PKCS#1 accepts two-prime RSA keys and retains the CRT components.
PKCS#8 attribute values must use supported universal DER types with at most
32 levels of nesting. The loader checks the values before discarding them.
The loader accepts one unencrypted PEM block of at most 32 KiB with its
closing boundary on a separate line. The decoded DER limit is 16 KiB.
For example, the following function checks a server identity at a Unix
timestamp in seconds.

```lean
import Tls.Identity

def serverIdentity (chain : Array ByteArray) (pem : String) (now : Int) :
    Except String Tls.Identity := do
  let key ← TLS13.X509.PrivateKey.decodePEM pem
  Tls.Identity.createWithKey chain key.toSigningKey .serverAuth now
```

Both constructors check strict DER, dates, digital-signature KeyUsage, endpoint
purpose and key correspondence. Ed25519 signs a local challenge. For ECDSA the
derived public point must equal the leaf point. For RSA the modulus and public
exponent must both match, and the modulus must be 2048–8192 bits. The private
exponent must be odd and satisfy `1 < d < n`. The identity constructor and
PKCS#1 loader check the same two-prime CRT relationships, including `p * q == n`,
the exponent congruences, both reduced exponents and `q * qInv ≡ 1 (mod p)`
([RFC 8017 §3.2](https://www.rfc-editor.org/rfc/rfc8017#section-3.2)).
These local checks use variable-time arithmetic and do not test primality.
For raw exponents, the constructor recovers candidate factors using
[NIST SP 800-56B Rev. 2, Appendix C.2](https://doi.org/10.6028/NIST.SP.800-56Br2)
and checks the product and both exponent congruences. If recovery fails,
the constructor rejects the key. Supply the CRT form for keys outside the
deterministic recovery bounds.
For example, the test key with `d = 2` or `qInv = 1` fails admission before
rotation. The native RSA operation verifies the public image of each
signature. Peer trust requires separate path validation.

Use `Tls.IdentityStore.create` with a validated identity and capture one
`store.snapshot` per handshake. Pass `snapshot.identity` to the client.
For a serverAuth identity, use `snapshot.identity.certificateChain` and
`snapshot.identity.signingKey` in the same server configuration.
`identity.ed25519Seed?` returns a seed only for Ed25519.

`store.rotate` publishes an already validated pair under a mutex and increments
the generation. Validate replacements before rotation. In-flight connections
keep their original snapshots. Callers own renewal, file watching and secret
storage. Neither Lean-managed heap copies nor upstream non-RSA HACL\*
stack frames have a physical zeroization guarantee.

For example, this resolver selects a server credential snapshot by SNI and
requires a client certificate with explicit clientAuth EKU. The application
still needs to authorize the verified client for the requested operation.

```lean
import Tls.Runtime

def acceptWorkload (transport : Tls.IO.Transport) (store : Tls.IdentityStore)
    (trust : TLS13.X509.Chain.TrustStore) : IO Tls.IO.ServerConnection :=
  Tls.IO.accept transport fun hello => do
    unless hello.serverName == some "api.example.test" do
      throw (IO.userError "unknown server name")
    let snapshot ← store.snapshot
    let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
    return {
      identity := snapshot.identity
      clientAuth := some { trustStore := trust, now } }
```

## Signature selection and entropy

The client selects the first compatible algorithm from the server's initial
CertificateRequest. Selection checks both the key family and the leaf's
SubjectPublicKeyInfo (SPKI), including restrictions on RSA-PSS keys.
A recognized `oid_filters` request requires the corresponding KeyUsage or
ExtendedKeyUsage extension and all requested bits or purposes on the leaf.
The client withholds its credential when those filters fail.
For CertificateVerify, a restricted PSS key must specify the selected hash,
matching MGF1 hash and exact digest-width salt length
([RFC 9846 §4.3.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.3)).
Each signature uses its own hash independently of the TLS transcript hash.

| Signing key | CertificateVerify | Per-signature `Signing.Entropy` |
| --- | --- | --- |
| `.ed25519` | Ed25519 | `{}` |
| `.p256` | ECDSA with SHA-256 | `{}` for RFC 6979 or a fresh 32-byte scalar |
| `.p384` | ECDSA with SHA-384 | `{}` for RFC 6979 or a fresh 48-byte scalar |
| `.p521` | ECDSA with SHA-512 | `{}` for RFC 6979 or a fresh 66-byte scalar |
| `.rsa` | RSA-PSS with SHA-256, SHA-384 or SHA-512 under the RSAE or PSS OID | `nonce` is a fresh 64-byte salt pool and `blind` is a fresh modulus-width blinding factor |

Leave ECDSA `nonce` unset to derive it from the signing key and digest
using [RFC 6979 §3.2](https://www.rfc-editor.org/rfc/rfc6979#section-3.2).
The pure client and server also support overrides via `clientSigningEntropy`
and `signingEntropy`. Use `HaclStar.Random.sampleScalar` for each override.
Never reuse a supplied nonce or derive it from the ECDHE scalar.

For RSA, sample the salt pool with `HaclStar.Random.bytes 64` and draw an
independent invertible factor using `HaclStar.Random.sampleRSABlinding key.n`.
RSA takes the first digest-width bytes of the pool. Refresh both fields for
each signature. The `Tls.IO` runtime supplies these inputs automatically.

## Trust and service identity

Supply parsed anchors and a current Unix timestamp in seconds. Use
`TLS13.X509.Chain.TrustStore.decodePEM` for all-or-nothing loading. For mixed
system bundles, `decodePEMResilient` loads only top-level certificates. It
reports framing errors and skipped certificates in input order, and fails
if no certificate loads. Review the diagnostics before relying on the
resulting trust set. Both `PeerAuthPolicy.now` and `ClientAuthPolicy.now` come
from the caller, including when using `Tls.IO`.

Both TLS roles use `Chain.validate` with a depth budget of 10 and at most
128 issuer attempts. The search checks issuer
signatures over retained DER, CA authority, validity, KeyUsage, EKU,
path length, critical extensions, name constraints and the
[RFC 9618 policy graph](https://www.rfc-editor.org/rfc/rfc9618).
Matching key identifiers prioritize candidate issuers. A rejected issuer or
path leaves alternatives available within the work budget. Trust anchors
participate in name and purpose checks. Policy processing starts below the
anchor. Each CertificatePolicies or PolicyMappings extension is limited to
256 entries. Self-issued intermediates are exempt from constraints on their own
names and from the path-length count. Their constraints still apply below them.

The authenticated client and server use `Certificate.decode` for the chain.
The request-only server uses `Certificate.decodePeer`, which accepts a broader
syntax, including a zero serial number. Both decoders retain the same path
extensions and their original bytes. They bound each certificate to 256
extensions and each serial number to 160 bits plus any required sign byte.
RSA modulus encodings are limited to 1025 octets. The receiving decoder
checks DSA integer widths without converting them to large numbers.

Issuer matching, self-issued detection and `directoryName` subtrees compare
ordered sequences of relative distinguished names (RDNs). Attribute order
within an RDN is irrelevant. Attribute types and duplicate counts must
match. Subtree checks compare a prefix of whole RDNs against the nonempty
subject and every `directoryName` SAN.

For [RFC 5280 §7.1](https://www.rfc-editor.org/rfc/rfc5280#section-7.1)
comparison, decoded PrintableString, UTF8String, BMPString and UniversalString
values use the [RFC 4518 §2](https://www.rfc-editor.org/rfc/rfc4518#section-2)
stored-value procedure. It removes characters such as soft hyphens, maps
separators and selected controls to spaces, folds case and normalizes to
Unicode 3.2 NFKC. Prohibited characters, including code points unassigned
in Unicode 3.2, cause preparation to fail. Section 2.5 imposes no bidi check.
For whole-value equality the key trims outer spaces and collapses internal
space runs. A space followed by a combining mark remains significant.

Failed preparation prevents issuer and self-issued matches and fails
applicable directory constraint checks, including exclusions.
`domainComponent` uses case-insensitive IA5String comparison. TeletexString
and other uninterpreted values retain exact typed DER comparison. Preparing
keys leaves the signed DER and application identity bytes unchanged.

DNS constraints permit the named domain and its descendants. A wildcard
SAN must fit within a permitted subtree when present
and cannot cover an excluded DNS subtree. A constrained URI SAN must include
a scheme and a DNS host. URI subtrees contain only a domain, without a
scheme or port. A bare URI host or email domain specifies one host. A
leading period requires at least one additional label. See
[RFC 5280 §4.2.1.10](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.10).

For clients, call `Tls.Client.startAuthenticated config peerAuth` or set
`config.peerAuth` before `start`. The policy requires a hostname. DNS names
match only dNSName SANs. By default, `PeerAuthPolicy.requireExplicitPurpose`
is false. When EKU is present, it must allow serverAuth or anyExtendedKeyUsage.
Set the flag to true to require explicit serverAuth. Use ASCII IDNA A-labels
for internationalized names.
Canonical dotted-decimal IPv4 and RFC 4291 IPv6 match only iPAddress SANs.
The standalone `TLS13.X509.Hostname.verifyHostnameWithProfile .libpq` opts
into legacy IPv4 spellings and DNS Common Name fallback when SAN is absent.
TLS uses the strict profile.

The authenticated helper uses the DNS name for SNI by default and omits SNI
for IP literals. An explicit `config.serverName` changes routing independently
of the authenticated name. The client rejects credentials without a server
trust policy. It checks the server signature, Finished, path, purpose and
hostname before disclosing its credential. It sends an empty Certificate when
requested without a suitable credential. Scope credentials to the intended
origins, including across redirects.

## Reading peer identity

| Configuration | Result after the peer's Finished verifies |
| --- | --- |
| Client with `peerAuth` | `verifiedPeerChain?` holds the validated server path. `peerCertificates` retains the original certificate list, including on resumption. |
| Client without `peerAuth` | Only the presented certificates are available. `verifiedPeerChain?` stays `none`. |
| Server with `clientAuth` and a valid client proof | `clientCertificateVerified` is true. `verifiedPeerChain?` holds the validated client path and `peerCertificates` holds the wire list. |
| Server with optional authentication and an empty list | `clientCertificateVerified` is false, the path is `none`, and `peerCertificates` is empty. |
| Server with `requestClientCertificate := true` | `unverifiedPeerPresentation` exposes the raw presentation after possession checks. `peerIdentity` remains available. There is no PKIX result. |

A `VerifiedChain` includes the selected trust anchor and may differ from the
wire list. Use its `leaf`, `path` and `anchor` only on an established connection.
Client-side wire certificates may be visible during the handshake. Server-side
pending fields are internal handshake state. Neither supplies authorization.

PSK-DHE resumption combines a cached credential with fresh key exchange.
The client recomputes the binder after a HelloRetryRequest, including a
cookie-only retry. Keep resumption tickets secret, protect their integrity
and scope them to the original service and policy. Use a separate
`Tls.SessionTicket.KeyRing` for each server authentication policy.
`ServerAcceptConfig.ticketKeys?` enables AES-256-GCM tickets. Its first key
issues new tickets and older keys allow decryption during rotation.
The authenticated client validates the cached chain at the current time.
A server configured with `clientAuth` requires a new handshake with
certificate authentication. Request-only servers issue identity-bearing
tickets only after client Finished verifies. Restoration rechecks the
certificate versions, leaf key algorithm and validity interval, active
compatibility profile and current RSA size policy.

Request-only servers offer only `rsa_pss_rsae_*` for RSA possession proofs,
so an RSA leaf must use the `rsaEncryption` public-key algorithm. Use
`clientAuth` for clients with RSASSA-PSS keys. All Ed25519 verification
rejects noncanonical encodings and public keys of order dividing eight.
Request-only servers apply the same key restrictions to restored identities.

Servers default to `clientAuth := none`. When configured, `ClientAuthPolicy`
defaults to requiring a certificate and explicit clientAuth EKU.
Set `required := false` to allow an empty list. An invalid presented
certificate still fails. Set `requireExplicitPurpose := false` to
allow absent EKU or anyExtendedKeyUsage. Request-only mode and `clientAuth`
are mutually exclusive. Certificate issuance, trust distribution, revocation
and mapping a verified peer to application permissions remain caller-owned.
The verifier does not check CRLs, OCSP status or Certificate Transparency.

## Tests and proofs

Run the following tests for multi-key handshakes, Finished publication,
trust, rotation, malformed keys and certificates, and parser mutation coverage.

```sh
bazel test //Test:private_key_test //Test:workload_identity_test //Test:x509_chain_test \
  //Test:wycheproof_test //Test:fuzz_property_test --lockfile_mode=error
```

See the [test suite](../README.md#test-suite) for the complete target counts,
live OpenSSL/Go/curl interoperability gates and native ASan/UBSan checks.
The keys under `Test/Fixtures` are public test data. After replacing
the Ed25519 credentials with `Test/Fixtures/Identity/regenerate.sh`, also run
`python3 Test/Fixtures/PKIX/regenerate.py` to reissue dependent fixtures.

The [authentication proofs](../AUTHENTICATION.md) cover the executable
transitions, selected signing scheme and the Finished boundary. The application
traffic secrets use the transcript through server Finished. Client Finished
additionally binds client Certificate and CertificateVerify. Post-handshake
client authentication is unsupported.
