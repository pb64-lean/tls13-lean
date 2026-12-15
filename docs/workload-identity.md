# Workload identity

Use `Tls.Client.Config.peerAuth` to authenticate a server. To require mutual
TLS, also set `Tls.Client.Config.identity` and `Tls.Server.Config.clientAuth`.
Once the handshake completes, use `state.verifiedPeerChain?` for authorization.
With `Tls.IO`, pass a `peerAuth` policy to `connect` and a server identity
and optional `clientAuth` policy to the `accept` resolver. Both connection
handles expose `conn.verifiedPeerChain?`.

## Credentials and rotation

`Tls.Identity.create chain seed purpose now requireExplicitPurpose` takes a
32-byte Ed25519 seed. For any supported signing family, use
`Tls.Identity.createWithKey chain signingKey purpose now requireExplicitPurpose`.
The key type is `Tls.Signing.Key`. The chain is a leaf-first array of DER
certificates, limited to ten certificates and 1 MiB in total. The wire limit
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
PEM keys require a matching closing boundary on its own line.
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
exponent must satisfy `1 < d < n`. If CRT components are supplied, the loader
checks their encoding, ranges and `p * q == n`. These structural checks do
not establish full RSA key consistency. The native RSA operation also verifies
the public image of each signature. Peer trust requires separate path validation.

Create an `IdentityStore` from a validated identity and capture one
`store.snapshot` per handshake. Pass `snapshot.identity` to the client.
For a serverAuth identity, use `snapshot.identity.certificateChain` and
`snapshot.identity.signingKey` in the same server configuration.
`identity.ed25519Seed?` returns a seed only for Ed25519.

`store.rotate` publishes an already validated pair under a mutex and increments
the generation. Validate replacements before rotation. In-flight connections
keep their original snapshots. Callers own renewal, file watching and secret
storage. The Lean heap has no private-key zeroization guarantee.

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
resulting trust set.

Both TLS roles use `Chain.validate`. The bounded search checks issuer
signatures over retained DER, CA authority, validity, KeyUsage, EKU,
path length, critical extensions, name constraints and the
[RFC 9618 policy graph](https://www.rfc-editor.org/rfc/rfc9618).
Matching key identifiers prioritize candidate issuers. A rejected issuer or
path leaves alternatives available within the work budget. Trust anchors
participate in name and purpose checks. Policy processing starts below the
anchor. Each CertificatePolicies or PolicyMappings extension is limited to
256 entries. Self-issued intermediates are exempt from constraints on their own
names and from the path-length count. Their constraints still apply below them.

Both certificate decoders retain the same path extensions, including the
original extension bytes. DNS constraints permit the named domain and its
descendants. A wildcard SAN must fit within a permitted subtree when present
and cannot cover an excluded DNS subtree. A constrained URI SAN must include
a scheme and a DNS host. URI subtrees contain only a domain, without a
scheme or port. A bare URI host or email domain specifies one host. A
leading period requires at least one additional label. See
[RFC 5280 §4.2.1.10](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.10).

For clients, call `Tls.Client.startAuthenticated config peerAuth` or set
`config.peerAuth` before `start`. The policy requires a hostname. DNS names
match only dNSName SANs. Use ASCII IDNA A-labels for internationalized names.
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

PSK resumption authenticates the new Finished using a cached credential.
Keep resumption tickets secret, protect their integrity and scope them to
the original service and policy. The authenticated client validates the
cached chain at the current time. A server configured with `clientAuth`
requires a new handshake with certificate authentication. Request-only
servers issue identity-bearing tickets only after client Finished verifies.
Restoration rechecks the leaf's validity interval, the active compatibility
profile and the current RSA size policy.

The default server `ClientAuthPolicy` requires a certificate and explicit
clientAuth EKU. Set `required := false` to allow an empty list. An invalid
presented certificate still fails. Set `requireExplicitPurpose := false` to
allow absent EKU or anyExtendedKeyUsage. Request-only mode and `clientAuth`
are mutually exclusive. Certificate issuance, trust distribution, revocation
and mapping a verified peer to application permissions remain caller-owned.

## Tests and proofs

Run `bazel test //Test:private_key_test //Test:workload_identity_test //Test:x509_chain_test` for
multi-key handshakes, Finished publication, trust, rotation and mixed-decoder
path tests. The keys under `Test/Fixtures` are public test data. After replacing
the Ed25519 credentials with `Test/Fixtures/Identity/regenerate.sh`, also run
`python3 Test/Fixtures/PKIX/regenerate.py` to reissue dependent fixtures.

The [authentication proofs](../AUTHENTICATION.md) cover the executable
transitions, selected signing scheme and the Finished boundary. The application
traffic secrets use the transcript through server Finished. Client Finished
additionally binds client Certificate and CertificateVerify. Post-handshake
client authentication is unsupported.
