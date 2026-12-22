# Authentication proofs

The opt-in Bazel target `//Tls:authentication` proves conditional peer
authentication and application-data origin for the executable client and server.
Import `Tls.Authentication.Session` for the composed contracts. Shipping clients
and servers can depend on `//Tls:engine` for the implementation or `//Tls:tls`
for the implementation and protocol laws.

For a single signature registry covering the whole run, use
`Session.client_run_authenticated_shared` or
`Session.server_run_authenticated_shared`. The per-delivery contracts are
`Session.client_run_authenticated` and `Session.server_run_authenticated`.
`Session.server_run_classified` also covers optional and disabled client authentication.

## Executable evidence

Successful `start` and `run` calls produce ordered delivery histories whose
plaintext concatenation is the API output. Inputs may contain arbitrary bytes
and arbitrary record or handshake fragmentation. Each delivery retains the
actual successful record opening, handshake source, and receiving-key generation.
The histories preserve authentication across KeyUpdate and directional closure.

Both shared contracts produce a `RunDeliveries` witness. It matches each event’s pre-open
state and ciphertext to a replay of the run in record order. An application
record with an empty fragment still contributes one event. In both roles,
`start_run_deliveries_exact` constructs the history and `RunDeliveries.unique`
proves that two histories of the same execution must be equal.

With `Config.peerAuth`, client evidence binds the published path to the same
decoded leaf used for SAN verification. The selected path ends at a configured
trust anchor and satisfies the time, critical-extension, issuer-signature, CA,
path-length, key-usage, purpose, name-constraint and policy checks.
Server evidence uses `Config.clientAuth`. Required authentication produces
peer evidence. Optional authentication permits an empty certificate list.
Both TLS roles call `TLS13.X509.Chain.validate` with a depth budget of 10 and
an issuer-attempt budget of 128. The same path checks enforce NameConstraints
and RFC 9618 policies. Only the standalone hostname API exposes the `.libpq`
fallback. Neither CRL/OCSP revocation nor Certificate Transparency is enforced.

Both histories keep `verifiedPeerChain?` empty until the peer's Finished
verifies. An empty list or a request-only presentation supplies no PKIX claim.

For certificate handshakes, canonical CertificateVerify transcripts select
actual registered signing calls. The ECDSA signing proofs identify the
supplied nonce or the nonce derived by RFC 6979 from the key and digest.
Canonical ClientHello and ServerHello encodings identify the generated public
shares and successful DH operations. Finished integrity binds the complete
transcript. The resulting application-key derivation, including each
`traffic upd` generation, determines the receiving key's peer, role, session,
and epoch. AEAD integrity then identifies the source of delivered plaintext.
Prior-seal evidence connects that source to a successful `Record.seal` call with
the exact plaintext fragment and wire bytes. `Tls.Authentication.Sending` refines
application writes to consecutive seal calls and their original plaintext slices.

For X25519MLKEM768, both directional calls check a 32-byte ML-KEM output
followed by a 32-byte X25519 output. `Agreement.hybrid_pq_robustness`
identifies the actual calls in a paired handshake and proves that equality
of the combined secrets is equivalent to equality of each pair of outputs.
`Tls.Hybrid.combiner_robustness` takes any predictor given a public view
and one component. On each success, slicing its prediction recovers the
other component. The conditional unpredictability of that other component
and secrecy preservation by HKDF remain separate assumptions.

For a resumed handshake, `Session.client_run_authenticated` gives
`ResumedClientDelivery` evidence for the selected PSK, fresh key exchange,
Finished and read keys. The current policy checks the cached certificates.
There is no new CertificateVerify signature on this path. Protect the
credential cache and bind tickets to their originating service and trust
policy. The shared signature registry contracts require corresponding
signature evidence.

On the server, `Tls.SessionTicket.authenticatedConfig` uses a
`SessionTicket.KeyRing` for AES-256-GCM authentication and encryption of
tickets. The listener must scope each ring to one service and trust policy.
The server skips PSK resumption and ticket issuance under `clientAuth`.
A request-only identity restored from a ticket is still unverified.
The server's SNI and ALPN routing inputs precede authentication.

## Assumptions

The model describes a finite symbolic execution with these inputs and assumptions.

- Configured trust anchors, validation time, hostname and purpose, credential
  ownership, and uncompromised signing keys.
- An application-assigned session registry, fresh ephemeral scalars, independent
  secret DH inputs at both endpoints, and a caller-owned state-use schedule.
  `Discipline.Exchange` registers the actual scalar inputs and
  `Discipline.consume_once` proves uniqueness of registered state revisions.
- Signature integrity and collision-free transcript comparisons for the finite
  signing and verification histories.
- Agreement and secrecy of the actual DH queries, and secrecy preservation by
  the finite HKDF calls used to derive Finished and application keys.
- Finished-MAC integrity, transcript binding, and separation of registered
  Finished keys, plus AEAD integrity and separation of registered directional epochs.
- Honest source registrations and a prior prefix of the application's seal
  schedule. Principal and session labels are supplied by that execution model.

Hash and key-separation assumptions apply to the listed finite comparisons.
There is no global injectivity assumption on hashes or HKDF. Signature integrity
requires an originating signed message, allowing alternative valid signatures
of that message.

The run proofs thread returned states within each invocation. The application
must enforce ownership across invocations and associate its operations with the
registered revisions. The pure API permits state copying. Cross-invocation
replay prevention and ownership remain application responsibilities.

`Tls.IO` gives one owner exclusive access to each transport and TLS state.
It serializes state transitions and checks cancellation before queued readers
and writers take ownership of their direction. A fatal error invalidates every
alias. The runtime bounds local fatal-alert delivery to 100 ms and interrupts
pending TCP operations through `HaclStar.TCP.abortAction`. It draws fresh inputs from
`HaclStar.Random` and uses RFC 6979 for ECDSA. Before each nonempty
application fragment it checks `TrafficKeys.shouldRekey` and proactively sends
KeyUpdate at the threshold. AES-GCM has a hard limit of 2^24 records per
directional key. Synchronization, transport and OS entropy lie outside the
pure run proofs.

For `Tls.IO.Transport.ofTCP`, Bazel and Lake use the descriptor shutdown shim
on stable Lean 4.35.0. Bazel requires that exact version. Lake uses native TCP
close on Lean 4.37+ within 4.x when the borrowed socket API and C symbols
match. Other builds, including 4.36.0, report an unavailable adapter at
capture and leave the socket usable. The sans-I/O APIs and custom
`Tls.IO.Transport` implementations remain available.

The paired session contracts cover Ed25519, NIST ECDSA and RSA-PSS signing
in both roles. Each signing event records its actual scheme. The single-signing
witnesses require scheme agreement because the same RSA key can sign using
different digests. Generic peer-origin contracts also accept external signing
evidence. An external peer implementation must
supply its own source correspondence and session/key registration evidence.

`HaclStar.Model.Corresponds` relates the model's byte functions to the existing
FFI bindings. `encryptFor_corresponds` and `decryptFor_corresponds` include
the TLS cipher suite's payload bounds. These correspondences do not verify
the C implementations. The conditional proofs establish no computational
security reduction, confidentiality, timing or physical zeroization guarantee.
Lean-managed secret copies and upstream non-RSA HACL\* stack frames can
outlive the logical lifetime of a secret.

## Assurance

The [three exact audits](README.md#exact-assurance-audits) cover **88 production
Lean modules** and **456 pinned principal theorem statements**. In namespace
order `HaclStar`, `TLS13`, `Tls`, the module counts are 18, 25 and 45, and
the theorem counts are 34, 65 and 357. All **36** `@[extern]` declarations
belong to `HaclStar`. Only `propext`, `Classical.choice` and `Quot.sound`
are allowed. The production sources have no `sorry`, `admit` or `partial`.

Of **43 Bazel test targets**, `bazel test //... --lockfile_mode=error` runs
38 tests and the 3 audits. They cover single-worker loopback TCP,
Wycheproof-inspired negative vectors and deterministic SplitMix64 mutation
tests. The two manual gates, `//Test:client_openssl_interop_test` and
`//Test:external_interop_test`, use loopback connections with OpenSSL, curl
and, when available, Go 1.24+.
The [portable ASan/UBSan harness](README.md#native-sanitizers) separately
exercises all 36 native entry points, including descriptor shutdown, borrowed
native close and the unsupported TCP path. The [Lake workflow](.github/workflows/lake.yml)
checks the pinned runtime on Linux and macOS, downstream sans-I/O clients on
4.36.0 and 4.37.1, socket preservation on 4.36.0 and native abort on 4.37.1.
These runtime checks complement the kernel proofs and do not change their assumptions.
