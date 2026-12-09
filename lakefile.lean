import Lake
open Lake DSL

/-!
IDE project model. Bazel remains the authoritative build because it compiles
and links the HACL* C shim; these libraries let sibling Lean projects resolve
the protocol and binding declarations in `lake serve`.
-/

package «tls13-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]

lean_lib «HaclStar» where
  roots := #[
    `HaclStar.Aead,
    `HaclStar.AesGcm,
    `HaclStar.ConstantTime,
    `HaclStar.Curve25519,
    `HaclStar.ECDSA,
    `HaclStar.ECDH,
    `HaclStar.MLKEM768,
    `HaclStar.Hex,
    `HaclStar.Hkdf,
    `HaclStar.Hmac,
    `HaclStar.Model,
    `HaclStar.P256,
    `HaclStar.Pbkdf2,
    `HaclStar.RSA,
    `HaclStar.Sha256,
    `HaclStar.Signature,
  ]

lean_lib «TLS13» where
  roots := #[
    `TLS13.KeySchedule,
    `TLS13.KeySchedule.Refinement,
    `TLS13.KeySchedule.Spec,
    `TLS13.X509,
    `TLS13.X509.Chain.Laws,
    `TLS13.X509.Hostname.Laws,
    `TLS13.X509.RSA.Laws,
  ]

lean_lib «Tls» where
  roots := #[
    `Tls.CipherSuite,
    `Tls.CipherSuite.Laws,
    `Tls.Signing,
    `Tls.PeerCertificate,
    `Tls.PeerTrust.Signature,
    `Tls.PeerTrust.Names,
    `Tls.PeerTrust.Policy,
    `Tls.PeerTrust,
    `Tls.SessionTicket,
    `Tls.SessionTicket.Laws,
    `Tls.Signing.Laws,
    `Tls.Record,
    `Tls.Record.Laws,
    `Tls.Record.Authentication,
    `Tls.Authentication.Agreement,
    `Tls.Authentication.Bytes,
    `Tls.Authentication.Cryptography,
    `Tls.Authentication.Delivery,
    `Tls.Authentication.Discipline,
    `Tls.Authentication.Finished,
    `Tls.Authentication.Keys,
    `Tls.Authentication.Peers,
    `Tls.Authentication.Primitives,
    `Tls.Authentication.Role,
    `Tls.Authentication.Sending,
    `Tls.Authentication.Session,
    `Tls.Authentication.Signing,
    `Tls.Handshake,
    `Tls.Hybrid,
    `Tls.Identity,
    `Tls.Client,
    `Tls.Client.Laws,
    `Tls.Client.Authentication,
    `Tls.Client.CertificateLaws,
    `Tls.Client.HelloLaws,
    `Tls.Client.StartSource,
    `Tls.Handshake.ServerHelloLaws,
    `Tls.Server,
    `Tls.Server.Laws,
    `Tls.Server.Authentication,
    `Tls.Server.FailureLaws,
    `Tls.Server.KeyExchangeLaws,
    `Tls.Server.SessionLaws,
    `Tls.Server.TranscriptLaws,
  ]
