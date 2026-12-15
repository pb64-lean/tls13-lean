# tls13-lean

[![CI](https://github.com/pb64-lean/tls13-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/pb64-lean/tls13-lean/actions/workflows/ci.yml)
[![Assurance](https://github.com/pb64-lean/tls13-lean/actions/workflows/assurance.yml/badge.svg?branch=main)](https://github.com/pb64-lean/tls13-lean/actions/workflows/assurance.yml)

A **TLS 1.3 (RFC 9846)** implementation in **Lean 4**. Use `Tls.IO` for authenticated connections over TCP or a custom transport. The underlying sans-I/O client and server state machines are also available directly. Three exact Bazel assurance targets check the executable protocol and its kernel-checked theorems (`bazel test //...`).

TLS state transitions, wire codecs, key-schedule derivations, padding/PSS/DER validation, and X.509 path verification are pure Lean. The `HaclStar` FFI package isolates the native primitives and OS entropy source.

The TLS implementation and its cryptographic primitives link no OpenSSL. The Lean runtime (`libleanshared.so`) may transitively link system libraries, including OpenSSL, depending on the Lean distribution.

---

## Supported Profile

| Area | Supported |
| --- | --- |
| **Cipher suites** | `TLS_AES_128_GCM_SHA256` (`0x1301`), `TLS_AES_256_GCM_SHA384` (`0x1302`), `TLS_CHACHA20_POLY1305_SHA256` (`0x1303`) |
| **Key exchange** | `X25519`, `secp256r1` (P-256), `secp384r1` (P-384), `secp521r1` (P-521), post-quantum hybrid `X25519MLKEM768`, client and server `HelloRetryRequest` with SHA-256 or SHA-384 `message_hash` |
| **Handshake signatures** | `Ed25519`, `ECDSA` (P-256/SHA-256, P-384/SHA-384, P-521/SHA-512), `RSA-PSS` (`rsa_pss_rsae_sha{256,384,512}` and `rsa_pss_pss_sha{256,384,512}`) for signing and verification in both roles |
| **Extensions & lifecycle** | `server_name` (SNI routing), `supported_versions`, `supported_groups`, `key_share`, `cookie`, `signature_algorithms`, `ALPN`, GREASE tolerance, proactive and peer-initiated `KeyUpdate`, directional `close_notify`, [TLS exporters](https://www.rfc-editor.org/rfc/rfc9846#section-7.5) on both endpoints |
| **Resumption** | Client and server PSK-DHE, including retries, `NewSessionTicket`, rotating AES-256-GCM ticket keys, and custom server ticket providers |
| **Client auth & mTLS** | [Multi-key workload identities](docs/workload-identity.md), Finished-gated `VerifiedChain` on both endpoints, and opt-in request-only possession checks |
| **X.509 & PKIX** | Strict DER and PEM, unencrypted PKCS#8, SEC1 and PKCS#1 private keys, exact signed bytes, EKU-aware path search, DNS/IP/URI/email name constraints, RFC 9618 policy processing, SAN-only hostname verification and RFC 5929 channel binding |

RSA signing and signature verification default to **2048–8192 bits**. Where available, `allowWeakRSA := true` relaxes only the minimum for legacy compatibility. The strict X.509 verifier and the client's server CertificateVerify check retain the minimum.

The server defaults to `CompatProfile.strict`. It requires an ordered, unique subset of supported groups in `key_share`, checks PSK modes and binders, and declines the `early_data` offer without negotiating 0-RTT. When both sides offer ALPN, a mismatch fails the handshake. Set `compatProfile := .go124` on `Tls.Server.Config` or `Tls.IO.ServerAcceptConfig` only for legacy compatibility. This relaxes ClientHello checks and request-only ECDSA curve binding, permits the Go HTTP/2 versus HTTP/1.1 ALPN exception, and rejects an early-data offer. The client always enforces strict server extension placement.

The library omits 0-RTT application data, post-handshake client authentication, CRL/OCSP revocation, and TLS 1.2 protocol state machines (though `HaclStar.ECDSA.signHandshakeDigest` / `verifyHandshakeDigest` expose bounded SHA-1/SHA-2 digest primitives for downstream TLS 1.2 callers).

*(RFC 9846 obsoletes RFC 8446; compatibility identifiers such as `rfc8446` and `masterSecret` remain where they name unchanged wire labels or RFC 8448 vectors.)*

---

## Quick Start

Bazel 8.5 (`.bazelversion`) is the authoritative build and links the native C/ASM primitives using the Lean 4.35.0 toolchain from `pb64-lean/rules_lean`.

```sh
# Run the hermetic tests and all three exact assurance audits
bazel test //... --lockfile_mode=error

# Exercise the portable scalar fallbacks (BearSSL AES-GCM + scalar SHA-256) on x86_64
bazel test //... --lockfile_mode=error --define tls13_force_scalar=true

# Run the two live loopback gates explicitly
bazel test //Test:client_openssl_interop_test --test_output=all
bazel test //Test:external_interop_test --test_output=all
```

### Using from Bazel (`MODULE.bazel`)

```starlark
bazel_dep(name = "tls13-lean", version = "0.1.0", repo_name = "tls13_lean")
archive_override(
    module_name = "tls13-lean",
    integrity = "<sha256-sri>",
    strip_prefix = "tls13-lean-<commit>",
    urls = ["https://github.com/pb64-lean/tls13-lean/archive/<commit>.tar.gz"],
)
```

Depend on `@tls13_lean//Tls:tls` (or `//TLS13:tls13`, `//HaclStar:haclstar`). Downstream native code that also needs HACL\* C primitives can depend on `@tls13_lean//HaclStar:hacl_c` to share a single compiled HACL\* archive without symbol duplication.

---

## Optional Lake Native Build

With Lean **4.35.0** on Linux or macOS (`x86_64` or `arm64`), run these commands from the repository root. The build uses Bash, a C compiler and archiver (`CC` and `AR`, defaulting to `cc` and `ar`), `tar`, `patch`, `curl` and either `sha256sum` or `shasum`.

```sh
lake build
lake exe tls13-lake-smoke
TLS13_FORCE_SCALAR=1 lake build
TLS13_FORCE_SCALAR=1 lake exe tls13-lake-smoke
```

`lake build` builds all three Lean libraries and `.lake/build/lib/libtls13_native.a`. Lake links the archive automatically into executables here and in downstream packages. For example, a sibling project can add `require «tls13-lean» from "../tls13-lean"` to its `lakefile.lean`.

The smoke test exercises the primitives and runs in-memory TLS 1.3 handshakes with X25519 and X25519MLKEM768 across all three cipher suites. It checks bidirectional application data, RFC 8446 §7.5 exporter agreement and `close_notify`. Setting `TLS13_FORCE_SCALAR=1` selects portable SHA-256 and BearSSL AES-GCM. Changing or unsetting it triggers a native rebuild without `lake clean`.

The [build script](scripts/build_lake_native.sh) verifies the same four SHA-256 pins as [`MODULE.bazel`](MODULE.bazel) before extracting HACL\*/Vale, BearSSL, Fiat-Crypto and mlkem-native. It applies the same [SHA-NI patch](third_party/hacl/sha_ni.patch) and compiles the same C and platform-specific assembly sources.

To share downloads or build offline, set `TLS13_LAKE_ARCHIVE_CACHE` to a directory containing the archives. Lake looks there first, then in `.lake/build/third_party/archives`. It accepts the URL basename or the archive's top-level directory name plus `.tar.gz`. Missing files download to the configured cache or the local directory by default. A hash mismatch stops the build.

Lake uses the host toolchain. **Bazel remains authoritative for hermetic builds and the three [exact assurance audits](#exact-assurance-audits)**.

## Live TLS interoperability

Both gates are tagged `manual` and `local`, so `bazel test //...` stays offline. They use loopback TCP, Bash 4+, GNU `timeout` and OpenSSL 3. The client gate needs OpenSSL 3.5+ for `openssl list -tls-groups -tls1_3`. The server tests also require curl and awk and run the Go cases when Go 1.24+ is on `PATH`. A failed group or Go version probe fails the corresponding gate.

**`//Test:client_openssl_interop_test`** drives `//Test:tls_external_client` against `openssl s_server`. It tests every pairing of the three cipher suites with fresh Ed25519, P-256 and RSA-2048 server certificates. It checks HTTP responses with 7-byte reads, X25519 and all three NIST groups, SHA-256 and SHA-384 HelloRetryRequest, and hybrid exchange and retry when OpenSSL supports X25519MLKEM768. It also compares 32 exporter bytes with OpenSSL, exchanges data after OpenSSL requests a KeyUpdate, authenticates an Ed25519 client and checks fatal alert 42 for the wrong hostname and an unrelated CA.

**`//Test:external_interop_test`** drives `//Test:tls_external_server` with OpenSSL `s_client` under each cipher suite, curl and optional Go `crypto/tls`. The server validates HTTP/1.1 requests before replying. OpenSSL presents Ed25519, P-256, P-384, P-521 and RSA-2048 client identities, exercising RSA-PSS with all three SHA-2 digests. The server checks for a verified path even when the client sends only the leaf. The gate also tests fragmented reads and group retries, then connects both Lean harnesses for HTTP, empty initial shares, cookie-only retry and mTLS.

To use the same scripts with Lake, run these commands from the repository root. The scripts detect the Lake binaries automatically. Set `TLS_CLIENT_BIN` and `TLS_SERVER_BIN` to override their paths.

```sh
lake build tls13-external-client tls13-external-server
Test/interop/client_openssl_interop_test.sh
Test/interop/external_interop_test.sh
```

For a single connection, start `.lake/build/bin/tls13-external-server 8443` in one terminal and run the client in another.

```sh
.lake/build/bin/tls13-external-client --port 8443 \
  --cafile Test/Fixtures/Tls/server_cert.pem --servername localhost \
  --suites aes256 --groups x25519,p256 --initial-shares none \
  --alpn http/1.1 --http-get / --expect OK
```

The client verifies the certificate chain and hostname against the supplied PEM anchors and the system clock. Only the explicit `--insecure-no-verify` switch disables verification, and it cannot be used with client credentials. For mTLS, supply `--client-cert` with a PEM chain and `--client-key` with an unencrypted Ed25519 PKCS#8 key (PEM or DER). The server uses public test credentials and fixed ephemeral keys. Keep it on loopback.

Use `--groups` to select the advertised groups and `--initial-shares` to send a subset on the first flight. The example defers all shares to force a retry. In the library, `Client.Config.offerX25519` defaults to `true`. Set it to `false` for NIST-only or hybrid-only offers. The server harness accepts `TLS13_TEST_SUITES` (comma-separated `aes128`, `aes256`, `chacha20` or `all`), `TLS13_TEST_RETRY_COOKIE` (cookie text) and `TLS13_TEST_CLIENT_CA` (PEM trust anchors for required client authentication).

## Continuous integration

On pushes to `main`, manual runs and the weekly schedule, [CI](.github/workflows/ci.yml) runs the shared Bazel workflow and builds the project with Lake on GitHub-hosted Linux and macOS. Both platforms use the Lean version in `lean-toolchain` and run the native smoke test. Linux repeats it with `TLS13_FORCE_SCALAR=1`, restores the default backend and runs both live gates. The separate [assurance workflow](.github/workflows/assurance.yml) runs on pull requests and pushes to `main`, combining the shared static scan with a check for standalone `admit` tactics.

---

## Architecture & Native Cryptography

```text
@hacl          (HACL* / Vale)      SHA-2/HMAC/HKDF, ChaCha20-Poly1305, X25519, Ed25519, P-256, Bignum64, Vale SHA-NI & AES-GCM
@bearssl       (BearSSL 0.6)       Constant-time portable aes_ct64 + ghash_ctmul64 AES-GCM fallback
@fiat_crypto   (MIT Fiat-Crypto)   64-bit P-224, P-256, P-384, P-521 field arithmetic and P-384 scalar arithmetic
@mlkem_native  (mlkem-native v2)   Portable C90 ML-KEM-768 (CBMC memory and type safety)
       │
       ▼  third_party/*/*.BUILD  (pinned http_archive, sha256-verified, zero OpenSSL)
//HaclStar:hacl_shim               HaclStar/shim/*.{c,h} (-std=gnu11 -Wall -Wextra -Werror)
       │
       ▼  @[extern] boundary       (35 pinned externs, all in HaclStar)
//HaclStar:haclstar                Lean bindings + guard theorems
       │
       ▼  Lean
//TLS13:tls13                      Key schedule (Spec + Refinement), strict DER/PEM, X.509, PeerURI/IP/Policies
//Tls:engine                       Record layer, handshake codecs, Client & Server engines, PeerTrust, Tls.IO
//Tls:tls                          Engine and protocol laws
//Tls:authentication               Authentication proofs audited by //Tls:tls_assurance
```

The native code targets **Linux and macOS on both `x86_64` and `arm64`**. The shims check buffer dimensions before invoking the primitives. On both operating systems, the RSA shim explicitly wipes its sensitive local buffers and Montgomery contexts. Linux additionally runs RSA on a guard-paged worker stack that is wiped after use, covering upstream HACL\* variable-length arrays. On macOS, upstream RSA stack frames are outside that wipe. Upstream HACL\* and BearSSL scratch frames in other primitives are outside the shims’ zeroization scope on both platforms.

`HaclStar.AesGcm.hardwareFeatures` reports raw CPU instruction flags. Only the x86_64 Vale backend currently accelerates AES-GCM. ARM64 uses portable BearSSL even when the CPU advertises AES and PMULL.

| Component | Upstream Source | Verification / Implementation Notes |
| --- | --- | --- |
| SHA-2, HMAC, HKDF, ChaCha20-Poly1305, X25519, Ed25519, P-256 | [hacl-star](https://github.com/hacl-star/hacl-star) (`504c2987`) | F\* / KaRaMeL verified C; runtime-dispatched Vale SHA-NI on Linux/macOS `x86_64` |
| AES-128/256-GCM | HACL\* Vale + [BearSSL 0.6](https://bearssl.org/) | Vale `aesgcm-x86_64-{linux,darwin}.S` (when CPUID confirms AES-NI + PCLMUL + AVX/OSXSAVE + SSE + MOVBE); constant-time `aes_ct64` + `ghash_ctmul64` fallback on ARM64 / older x86_64 |
| RSA private ops (raw & 2-prime CRT) | HACL\* `Hacl_Bignum64` | Constant-time `Hacl_Bignum64` exponentiation, fixed-round constant-time composite blinding inverse, double public-exponent fault check (never falls back to `d` in CRT mode), wipeable guard-paged worker stack on Linux |
| NIST P-224 / P-384 / P-521 ECDSA & P-384 / P-521 ECDH | [MIT Fiat-Crypto](https://github.com/mit-plv/fiat-crypto) (`5899c99a`) + `Hacl_Bignum64` | Coq-verified 64-bit field arithmetic, Renes–Costello–Batina complete homogeneous projective curve ops (`a = -3`, cofactor 1), 4-bit fixed-window constant-time scalar multiplication |
| ML-KEM-768 | [mlkem-native](https://github.com/pq-code-package/mlkem-native) v2.0.0 (`d1b2fe78`) | Deterministic portable C90 (`MLK_CONFIG_NO_RANDOMIZED_API`) with CBMC proofs of memory and type safety. Upstream HOL Light proofs cover native assembly backends disabled in this build. |

---

## Repository Layout

| Directory | Contents |
| --- | --- |
| `HaclStar/` | 17 Lean modules (`Aead`, `AesGcm`, `ConstantTime`, `Curve25519`, `ECDH`, `ECDSA`, `Hex`, `Hkdf`, `Hmac`, `MLKEM768`, `Model`, `P256`, `Pbkdf2`, `RSA`, `Random`, `Sha256`, `Signature`) and `shim/` (C adapters and headers) |
| `TLS13/` | RFC 8446 §7.1 / §7.5 key schedule (`KeySchedule`, `Spec`, `Refinement`) and X.509 stack (`DER`, `PEM`, `PrivateKey`, `Time`, `OID`, `Certificate`, `Chain`, `Hostname`, `NameConstraints`, `RSA`, `Signature`, `ChannelBinding`, `PeerIP`, `PeerURI`, `PeerNames`, `PeerPolicies`, `PeerQuote`, `PeerUnicode`) |
| `Tls/` | Record layer (`Record`), cipher suites (`CipherSuite`), signing (`Signing`), hybrid PQ (`Hybrid`), session tickets (`SessionTicket`), handshake codecs (`Handshake`), `Client` and `Server` engines, `Runtime` (`Tls.IO`), `Identity`, `PeerCertificate`, `PeerTrust`, and `Authentication/` proofs |
| `Test/` | Hermetic test suites, fixtures (`Test/Fixtures/`), native smoke test, and client and server loopback harnesses |
| `third_party/` | Bazel overlays (`hacl`, `bearssl`, `fiat_crypto`, `mlkem_native`) and Vale SHA-NI dispatch patch |
| `docs/` | [docs/workload-identity.md](docs/workload-identity.md); see also [AUTHENTICATION.md](AUTHENTICATION.md) |

---

## Authenticated connections

Import `Tls.Runtime` and give each connection exclusive use of its transport.
For example, this client uses a connected socket and the caller's current
certificate validation policy.

```lean
import Tls.Runtime

def sendRequest (socket : Std.Async.TCP.Socket.Client)
    (policy : Tls.Client.PeerAuthPolicy) (request : ByteArray) : IO (Option ByteArray) := do
  let transport ← Tls.IO.Transport.ofTCP socket
  let conn ← Tls.IO.connect transport policy
  conn.write request
  let firstChunk ← conn.read
  conn.close
  return firstChunk
```

`read` returns up to 16,384 bytes by default. Repeat it to read a complete
application message. Only the peer's `close_notify` yields `none`. An earlier
transport EOF raises `unexpectedEOF`. `close` sends `close_notify` and shuts down
the write side. Reads and writes can block independently. All writers share
one ordered queue for application records and protocol replies. A failed
write or fatal protocol error invalidates every alias and closes the transport.
Custom transports must send the entire buffer or throw. Implement
`shutdownWrite` for graceful half-close and `close` to abort both directions,
wake any blocked receive and prevent later receives from blocking.

For servers, `Tls.IO.accept transport resolveConfig` calls the resolver with
the first parsed ClientHello. Use `hello.serverName` and `hello.alpnProtocolBytes`
to select an identity and policy in `Tls.IO.ServerAcceptConfig`. These are
unauthenticated routing hints. The text view `hello.alpnProtocols` omits
non-UTF-8 offers. Negotiation compares the original protocol bytes.
The pure equivalent, `Tls.Server.peekClientHello`, returns `none` for incomplete input. Retain the original bytes, append new
input, and feed the full buffer once to the selected server.

Both handles expose `verifiedPeerChain?`, `alpnSelected`, `resumed`,
`exportKeyingMaterial` and `requestKeyUpdate`. After `requestKeyUpdate true`,
wait for a peer KeyUpdate before requesting another peer update. Local-only
rotations remain available. The runtime rotates application
keys before writes within 1,024 records of the suite limit. Use
`rekeyThreshold` to rotate earlier. The record layer enforces a hard limit of
2^24 records per AES-GCM key and 2^64 − 1 per ChaCha20-Poly1305 key
([RFC 9846 §5.5](https://www.rfc-editor.org/rfc/rfc9846#section-5.5)).

Both endpoints check handshake lengths as soon as the four-byte header arrives.
They retain fragments separately until a complete message is available.
Use `state.handshakeBuffer.size` for a constant-time byte count.
Reading `state.handshakeBuffered` materializes the retained bytes in wire order.
The client allows a 1 MiB Certificate body, 64 bytes for Finished, one byte
for KeyUpdate and 64 KiB for each other accepted message. The server limits
ClientHello to 64 KiB and enforces `ClientAuthPolicy.maximumCertificates` while
decoding the certificate list. When declining early data, the strict server
discards at most 64 KiB of early ciphertext, including record headers.

Both endpoints reject a third compatibility ChangeCipherSpec during a handshake
and a fifth `user_canceled` alert on a connection. They also limit consecutive
received KeyUpdates to 16 and empty application records to 32. Sending or
receiving nonempty application data resets both of these last two counters.

### Resumption and key rotation

Set `ServerAcceptConfig.ticketKeys?` to a `Tls.SessionTicket.KeyRing` with a
distinct four-byte ID and a fresh 32-byte secret per key. The first key
issues tickets. Keep old keys in the array while accepting outstanding tickets.
Use separate rings for unrelated virtual hosts and authentication policies.
The built-in codec checks both the latest issue time and the original
creation time. Renewals retain the original seven-day expiry. The default
maximum future clock skew is 60 seconds. Servers using `clientAuth` perform
a fresh certificate handshake.

On the client, call `conn.exportResumptionTickets` after processing server
records. The runtime retains up to eight recent tickets. Store these PSKs in
a protected cache scoped to the same server and trust policy. Pass one as
`ClientOptions.resumptionTicket` on a new connection. Before offering the
ticket, the client checks the cached leaf against the authenticated hostname
and any SNI it sends. It rechecks the original certificate chain under the
current policy on resumption.
If the ticket expires or the server declines it, the client can complete
a full handshake.

## Sans-I/O Design & Caller Obligations

`Tls.Client` and `Tls.Server` leave network I/O, clock access, entropy and connection ownership to the caller.

- Thread each connection `State` linearly. Reusing an earlier state for two writes can reuse AEAD nonces. Check `TrafficKeys.shouldRekey` before writing and use `requestKeyUpdate` to rotate keys.
- Draw fresh handshake randoms, ephemeral keys, ML-KEM seeds or coins and RSA signing inputs using `HaclStar.Random`. It uses Linux `getrandom` or macOS `arc4random_buf` and rejects requests above 1 MiB. ECDSA defaults to [RFC 6979](https://www.rfc-editor.org/rfc/rfc6979#section-3.2).
- **Close immediately on a peer fatal alert** without sending a reply or flushing pending application writes ([RFC 9846 §6.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-6.2)).
- **For local errors** reported by `Tls.Client.feedWithFailure` or `Tls.Server.feedWithFailure` that call for a fatal alert, send the committed records in `Failure.wireBytes` before the alert sealed from `Failure.state`. The alert is plaintext before ServerHello and uses the current write keys afterward. Close immediately after sending it. In both fatal cases, discard the connection state and all prior aliases.
- Supply the certificate validation time in Unix seconds and pre-parsed trust anchors. For tickets, use Unix nanoseconds. Give each connection a unique 12-byte AES-GCM nonce and four fresh age-mask bytes for `SessionTicket.authenticatedConfig`, or provide your own authenticated codec.
- Before feeding a potential HelloRetryRequest, update the client clock with `state.withTicketTime nowNanos`. While waiting for the second ClientHello, rebuild the server's `SessionTicket.authenticatedConfig` with the current time, the same key snapshot, and the connection's still-unused nonce and age mask. Both callbacks capture the time. The IO runtime handles both updates automatically.
- Call `Client.exportResumptionTickets state nowNanos` when each batch of tickets arrives. Drain `state.receivedTickets` after caching to preserve receipt times. Supply `Client.Config.resumptionTicket` and `nowNanos` on reuse. Set `requestTickets := false` to omit PSK modes when connecting without a ticket.
- Both engines process complete records in wire order before reporting a later framing error. They ignore bytes after `close_notify`, even in the same chunk.
- On transport EOF call `Client.receiveEOF state` or `Server.receiveEOF state`. Only a peer's orderly close succeeds. A bare EOF, a local-only close or a fatal shutdown returns `unexpectedEOF`.
- Sealing a fatal alert or processing one from the peer sets `fatalClosed`, closes both directions, and drops the traffic and exporter secrets in the returned state. Further feeds, writes, closes, key updates, fatal alerts and exports fail.

Used in sibling repositories including `lean-object-store`, `pg-lean`, `grpc-lean`, `http2-lean`, and `ws-lean`.

### Peer verification and mutual TLS

Configure `Client.Config.peerAuth` and, for mutual TLS, `Server.Config.clientAuth`.
Both use `TLS13.X509.Chain.validate`. Both certificate decoders preserve the
same name and policy constraints. Candidate paths are checked during search
so an unsuitable cross-signature can be skipped. RSA certificate signatures
support PKCS#1 v1.5 and PSS with SHA-256, SHA-384 or SHA-512. PSS requires the
same digest for MGF1, a digest-length salt and trailer field 1.

Use `Chain.TrustStore.decodePEM` for strict bundles or
`Chain.TrustStore.decodePEMResilient` for supported anchors and per-block
diagnostics. Neither reads system files. `Hostname.verifyHostname` requires a
matching DNS or IP SAN and rejects legacy IPv4 spellings. Only the standalone
`Hostname.verifyHostnameWithProfile .libpq` enables DNS Common Name fallback
when SAN is absent.

After the peer's Finished verifies, `state.verifiedPeerChain?` exposes the
selected path from leaf through trust anchor. The peer's wire list can differ
from that path. An optional empty client certificate or request-only proof
leaves the verified path absent. Use `state.unverifiedPeerPresentation` to
access request-only data.

Use `Tls.Identity.create` for an Ed25519 seed or `Tls.Identity.createWithKey`
for any supported `Tls.Signing.Key`. Use `TLS13.X509.PrivateKey.decodePEM` and
`key.toSigningKey` to load an unencrypted key. RSA handshakes need fresh
salt and blinding in `clientSigningEntropy` or server `signingEntropy`.
See [workload identity](docs/workload-identity.md) for key checks, entropy
requirements, rotation and the difference between presentation and trust.

### HelloRetryRequest

`Tls.Client.start` advertises all configured groups and sends all their shares by default. Set `initialKeyShareGroups := some #[.x25519]` to send only X25519 while keeping the other configured groups available for retry. The array must be a unique subsequence of the configured groups in wire order (X25519MLKEM768, X25519, P-256, P-384, P-521). Use `some #[]` to send an empty key-share vector. These settings control which public shares go on the wire. The client still derives and validates the configured keys at startup.

`Tls.Server.Config.retryCookie := some bytes` requests a cookie echo even when a usable share is present. In that case the client repeats its original shares byte for byte. If no mutual share is present, the server requests both the cookie and one new share. With the default `none`, the server requests a new share only when its group selection requires one. The cookie must be nonempty. Before sending a retry, the server checks that the echo and any replacement key share fit within the 65,536-byte ClientHello body limit. Oversized cookies return `invalidConfig`. The server keeps the expected bytes until it validates the second ClientHello.

The first ClientHello record uses legacy record version `0x0301`. Continuations, the second ClientHello, and strict plaintext alerts (including routing failures) use `0x0303`. Before selecting a group or sending a retry, the strict server requires `supported_groups`, `key_share` and `signature_algorithms` when the client offers no PSK. With a PSK, `supported_groups` and `key_share` must still appear together. An empty `key_share` vector requests a retry. After a retry the server compares the ordered extension bytes, excluding only `key_share`, `cookie`, `pre_shared_key`, `early_data` and `padding`.

Write the `wireBytes` returned by each `feed` in order. After a retry these include the second ClientHello, preceded by a single compatibility ChangeCipherSpec when the client uses a nonempty legacy session ID. Both peers fragment large retry messages across records. The client rejects a second retry, a request for a share it already sent, or a final ServerHello that changes the retry's suite or requested group.

---

## Verification & Proof Assurance

Two distinct layers are machine-checked, and their boundary is enforced mechanically rather than left to prose:

1. **Lean protocol & X.509 laws (checked by Lean's kernel in this repo):** Proofs are stated directly over the executable definitions — not a separate abstract model — covering:
   - **Key schedule:** `TLS13.KeySchedule.Spec` encodes RFC 8446 §7.1's derivation tree as data; `Refinement` proves the executable SHA-256 and SHA-384 schedules compute that exact tree for any abstract HKDF, plus byte-exact `HkdfLabel` encoding (`hkdfLabel_bytes`), linked directly into both engines.
   - **DER & X.509:** Strict DER single-TLV framing canonicity (`Reader.readTLV_canonical`, `decode_canonical`), exact-slice retention (`Certificate.decode_tbs_encoded`), issuer verification over retained TBS bytes (`Chain.checkIssuer_verifies`), leaf KeyUsage, path-wide EKU and name constraints, policy validation, SAN-only identities, RSA-PSS guards, and `PeerTrust` / `PeerPolicies` / `PeerURI` / `PeerIP` invariants.
   - **Record & Handshake codecs:** Byte conservation, fragmentation independence, `open`/`seal` inversion parametric over the AEAD, non-wrapping sequence progression, ClientHello canonicity (`parseClientHello_canonical`), retry transcript construction (`acceptHelloRetryRequest_messageHash`), exact cookie and key-share checks (`checkRetryClientHello_cookie`), retry equality (`checkRetryClientHello_body_eq`), permitted extension changes (`checkRetryClientHello_permitted_deltas`), and finite write-trace `(key, nonce)` distinctness. `run_nonce_nodup` requires distinct AEAD keys in the deterministic `runWriteEpochs` list. `run_nonce_trace_spec` also ties each key and IV to its scheduled traffic secret. The server’s `feedWithFailure_write_error` accounts for the full output retained on failure, including any retained signing prefix. A fatal alert uses the final write epoch before the trace terminates.
   - **Hybrid key exchange** checks two 32-byte contributions. `Tls.Hybrid.combiner_injective` and `Tls.Authentication.Agreement.hybrid_pq_robustness` tie shared-secret agreement to both underlying results. `Tls.Hybrid.combiner_robustness` reduces prediction of the concatenation to prediction of the remaining component when either component is known.
   - **State machines & Authentication:** Phase-indexed `State.WellFormed` invariants, `Finished`-gated transition to `connected`, plaintext delivery only while `connected`, orderly half-close / KeyUpdate laws, session-ticket & client-certificate laws, and conditional peer-authentication / application-origin theorems in `//Tls:authentication` (see [AUTHENTICATION.md](AUTHENTICATION.md)).
2. **Native C/ASM primitives (external verification + empirical KATs):** The build relies on upstream F\*/Vale, Coq, and CBMC proofs within the scopes described above. NIST, RFC, OpenSSL, and Go test vectors exercise the primitives through the `HaclStar/shim/*.c` adapters. **If a theorem and a known-answer test ever disagree, the test wins and the specification is wrong.**

### Exact Assurance Audits

`bazel test //...` runs three `lean_assurance_test` targets that inspect the compiled Lean environment with `policy_mode = "exact"` (see [assurance.bzl](assurance.bzl)).

| Target | Scope |
| --- | --- |
| [`//HaclStar:haclstar_assurance`](HaclStar/BUILD.bazel) | Pins 35 FFI symbols, 34 opaque constants, `HaclStar.Model.native_corresponds`, input/output guards and exact native targets |
| [`//TLS13:tls13_assurance`](TLS13/BUILD.bazel) | Key schedule and exporter refinement, DER canonicity, X.509 chain, hostname, RSA, P-224 and peer policy |
| [`//Tls:tls_assurance`](Tls/BUILD.bazel) | Records, suites, signing, key exchange, tickets, PKIX, state machines, both exporters, authentication and the runtime shell |

The build files enumerate all principal theorems. The two protocol audits
use [exact statement pins](assurance_types.bzl).

Every audited constant closes over **at most** the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorryAx`, no `native_decide`, no `bv_decide`/LRAT axioms, and **zero production `@[extern]` declarations outside `HaclStar`**.

### Trusted Computing Base

The trusted computing base includes the OS randomness source, `HaclStar/shim/*.{c,h}`, the four pinned C/ASM archives (`@hacl`, `@bearssl`, `@fiat_crypto`, `@mlkem_native`), the Lean 4.35.0 compiler/runtime (including GMP `Nat` used for public-operand RSA verification), and the Bazel/Nix toolchain pins. Secret-bearing Lean structures omit `Repr` and drop handshake secrets on completion, but Lean heap allocations are not zeroized.

---

## Test Suite

`bazel test //...` runs the following hermetic tests and exact audits.

| Group | Targets |
| --- | --- |
| **Native crypto KATs & edge cases** | `hacl_kat_test`, `aes_gcm_test` (Vale + BearSSL), `rsa_test` (raw & CRT, blinding, faults), `nist_ec_test` (P-224/256/384/521 ECDSA & ECDH), `mlkem768_test` (FIPS 203 ACVP + implicit rejection), `pbkdf2_test`, `tls_ecdh_primitive_test`, `tls_mlkem_primitive_test` (100 Go vectors), `tls_p224_primitive_test` |
| **TLS 1.3 protocol & engines** | `tls_record_test`, `tls_control_test`, `tls_client_test`, `tls_handshake_test`, `tls_cipher_suite_test`, `tls_signing_test`, `tls_rsa_test`, `tls_ecdsa_test` (RFC 6979 and OS samplers), `tls_runtime_test`, `tls_p224_test`, `tls_key_exchange_test`, `tls_session_test`, `tls_peer_certificate_test`, `tls_server_interop_test`, `workload_identity_test`, `exporter_test` (RFC 8446 §7.5 against OpenSSL) |
| **X.509 & PKIX** | `private_key_test`, `x509_der_test`, `x509_certificate_test`, `x509_chain_test`, `x509_signature_test`, `x509_hostname_test`, `x509_channel_binding_test`, `peer_ip_test`, `peer_uri_test` (2,946 Go vectors), `peer_trust_test`, `peer_policies_test` |
| **Assurance audits** | `//HaclStar:haclstar_assurance`, `//TLS13:tls13_assurance`, `//Tls:tls_assurance` |

---

## License

Licensed under the Apache License, Version 2.0 ([LICENSE](LICENSE)). The Go Authors’ [BSD-3-Clause license](GO-LICENSE) covers Go-derived production X.509 and peer-trust code in `Tls/PeerTrust*`, `Tls/PeerCertificate.lean`, `TLS13/X509/NameConstraints.lean`, and `TLS13/X509/Peer*`, as well as Go-derived test fixtures. The four pinned native archives retain their own permissive licenses (HACL\*: MIT/Apache-2.0, BearSSL: MIT, MIT Fiat-Crypto: MIT/Apache-2.0/BSD-1-Clause, `mlkem-native`: MIT/Apache-2.0/ISC).
