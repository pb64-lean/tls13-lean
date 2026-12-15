# Authentication proofs

The opt-in Bazel target `//Tls:authentication` proves conditional peer
authentication and application-data origin for the executable client and server.
Import `Tls.Authentication.Session` for the composed contracts. Shipping clients
and servers need only `//Tls:tls`.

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

Both shared contracts require `RunDeliveries`. It matches each event’s pre-open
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

## Assumptions

The model describes a finite symbolic execution. Its parameters include:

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
  Finished keys; AEAD integrity and separation of registered directional epochs.
- Honest source registrations and a prior prefix of the application's seal
  schedule. Principal and session labels are supplied by that execution model.

Hash and key-separation assumptions apply to the listed finite comparisons.
There is no global injectivity assumption on hashes or HKDF. Signature integrity
requires an originating signed message, allowing alternative valid signatures
of that message.

The run proofs thread returned states within each invocation. The application
must enforce ownership across invocations and associate its operations with the
registered revisions. The pure API permits state copying; the origin contracts
do not assert cross-invocation anti-replay or enforce that ownership discipline.
The `Tls.IO` shell serializes state transitions, orders ciphertext delivery
under a separate write lock and invalidates all aliases on fatal errors.
The locks and transport behavior are outside the pure run proofs.

The paired session contracts cover Ed25519, NIST ECDSA and RSA-PSS signing
in both roles. Each signing event records its actual scheme. The single-signing
witnesses require scheme agreement because the same RSA key can sign using
different digests. Generic peer-origin contracts also accept external signing
evidence. An external peer implementation must
supply its own source correspondence and session/key registration evidence.

`HaclStar.Model.Corresponds` relates the model's byte functions to the existing
FFI bindings. It is separate from cryptographic security assumptions and does
not verify the C shims. These are conditional kernel proofs, not a computational
security reduction or a confidentiality or timing theorem.

## Assurance

The three Bazel assurance targets audit the complete first-party import closure,
pin principal theorem statements, and allow only Lean's standard axioms. The
native boundary comprises 35 pinned extern declarations in `HaclStar`,
including HMAC-SHA512 and the OS randomness source.

Run `bazel test //...` for the hermetic tests and proof audits. The separate
`//Test:external_interop_test` gate exercises OpenSSL, curl, Go, fragmented reads,
HelloRetryRequest, and mutual TLS; Go must be on the test's `PATH` to run all cases.
