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

Client evidence uses `Config.peerAuth`: the selected certificate path ends at a
configured trust anchor; its certificates satisfy time, critical-extension,
issuer-signature, CA, path-length, key-usage, and purpose checks. Hostname evidence
uses the same decoded leaf. Server evidence uses `Config.clientAuth`; required
authentication produces peer evidence, while optional authentication permits an
empty certificate and disabled authentication makes no client-identity claim.

Canonical CertificateVerify transcripts select actual registered signing calls.
Canonical ClientHello and ServerHello encodings identify the generated public
shares and successful DH operations. Finished integrity binds the complete
transcript. The resulting application-key derivation, including each
`traffic upd` generation, determines the receiving key's peer, role, session,
and epoch. AEAD integrity then identifies the source of delivered plaintext.
Prior-seal evidence connects that source to a successful `Record.seal` call with
the exact plaintext fragment and wire bytes. `Tls.Authentication.Sending` refines
application writes to consecutive seal calls and their original plaintext slices.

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

The paired native-session contracts use the library's Ed25519 signing calls.
Generic peer-origin contracts also accept external signing-source evidence for
other supported verification algorithms. An external peer implementation must
supply its own source correspondence and session/key registration evidence.

`HaclStar.Model.Corresponds` relates the model's byte functions to the existing
FFI bindings. It is separate from cryptographic security assumptions and does
not verify the C shims. These are conditional kernel proofs, not a computational
security reduction or a confidentiality or timing theorem.

## Assurance

The three Bazel assurance targets audit the complete first-party import closure,
pin principal theorem statements, and allow only Lean's standard axioms. The
native boundary comprises 33 existing HACL* extern declarations across 13 modules
in the 16-module `HaclStar` package.

Run `bazel test //...` for the hermetic tests and proof audits. The separate
`//Test:external_interop_test` gate exercises OpenSSL, curl, Go, fragmented reads,
HelloRetryRequest, and mutual TLS; Go must be on the test's `PATH` to run all cases.
