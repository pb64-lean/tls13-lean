module

public import HaclStar.Hkdf
public import HaclStar.Hmac
public import HaclStar.Sha256

set_option backward.do.legacy true

public section

/-!
TLS 1.3 key schedule (RFC 8446 §7.1), for SHA-256 and SHA-384 cipher suites.

The cryptographic core is HKDF-Extract/Expand (`HaclStar.Hkdf`); this module
adds the pure-Lean labelled-derivation layer on top: `HKDF-Expand-Label`,
`Derive-Secret`, and the extract steps that chain the Early / Handshake /
Master secrets. Everything here is a total function of its inputs — the state
machine that sequences these calls with real handshake transcripts lives above.
-/

namespace TLS13
namespace KeySchedule

open HaclStar

/-- The transcript/HKDF hashes used by the represented TLS 1.3 suites.
This selects cryptographic primitives, independently of the key-exchange group. -/
inductive Hash where
  | sha256
  | sha384
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Hash

@[expose] def length : Hash → Nat
  | .sha256 => 32
  | .sha384 => 48

def digest : Hash → ByteArray → ByteArray
  | .sha256 => HaclStar.sha256
  | .sha384 => HaclStar.sha384

def hmac : Hash → ByteArray → ByteArray → ByteArray
  | .sha256 => HaclStar.hmacSha256
  | .sha384 => HaclStar.hmacSha384

def extract : Hash → ByteArray → ByteArray → ByteArray
  | .sha256 => Hkdf.extractSha256
  | .sha384 => Hkdf.extractSha384

def expand : Hash → ByteArray → ByteArray → UInt32 → ByteArray
  | .sha256 => Hkdf.expandSha256
  | .sha384 => Hkdf.expandSha384

end Hash

/-- Output length retained by the original SHA-256 API. -/
def hashLen : Nat := Hash.sha256.length

/-- The all-zero HashLen-byte string — TLS 1.3's `0` for a secret-sized value
(the default salt and the no-PSK / no-(EC)DHE inputs). -/
def zerosFor (hash : Hash) : ByteArray :=
  ByteArray.mk ((List.replicate hash.length (0 : UInt8)).toArray)

def zeros : ByteArray := zerosFor .sha256

private def u16be (n : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (n >>> 8), UInt8.ofNat n]

/-- The `HkdfLabel` structure serialized per RFC 8446 §7.1:
`length` (uint16), then `"tls13 " ++ label` and `context`, each with a one-byte
length prefix. `label` is expected to be 1..249 bytes and `context` ≤ 255. -/
def hkdfLabel (length : Nat) (label context : ByteArray) : ByteArray :=
  let full := "tls13 ".toUTF8 ++ label
  u16be length
    ++ ByteArray.mk #[UInt8.ofNat full.size] ++ full
    ++ ByteArray.mk #[UInt8.ofNat context.size] ++ context

/-- Check the RFC 9846 §7.1 length bounds, including the seven-byte minimum
for the prefixed label. -/
def hkdfLabel? (length : Nat) (label context : ByteArray) : Option ByteArray := do
  guard (length ≤ 65535 && 1 ≤ label.size && 6 + label.size ≤ 255 && context.size ≤ 255)
  pure (hkdfLabel length label context)

/-- `HKDF-Expand-Label(secret, label, context, length)`. -/
def expandLabelFor (hash : Hash) (secret : ByteArray) (label : String) (context : ByteArray)
    (length : Nat) : ByteArray :=
  hash.expand secret (hkdfLabel length label.toUTF8 context) (UInt32.ofNat length)

/-- Check the PRK, label encoding and RFC 5869 expansion limit before calling
the native primitive. A valid zero-length expansion returns `some ByteArray.empty`. -/
def expandLabelFor? (hash : Hash) (secret : ByteArray) (label : String) (context : ByteArray)
    (length : Nat) : Option ByteArray := do
  guard (hash.length ≤ secret.size && secret.size < UInt32.size && length ≤ 255 * hash.length)
  let info ← hkdfLabel? length label.toUTF8 context
  let out := hash.expand secret info (UInt32.ofNat length)
  guard (out.size == length)
  pure out

/-- `Derive-Secret(secret, label, transcriptHash)` — `HKDF-Expand-Label` with the
transcript hash as context and the hash length as the output length. The caller
passes the already-computed hash of the handshake messages,
so this stays independent of transcript bookkeeping. -/
def deriveSecretFor (hash : Hash) (secret : ByteArray) (label : String)
    (transcriptHash : ByteArray) : ByteArray :=
  expandLabelFor hash secret label transcriptHash hash.length

/-- Early Secret = `HKDF-Extract(0, PSK)`. With no pre-shared key, `psk` is the
all-zero string, giving RFC 8448's `33ad0a1c…`. -/
def earlySecretFor (hash : Hash) (psk : ByteArray := zerosFor hash) : ByteArray :=
  hash.extract (zerosFor hash) psk

/-- Handshake Secret = `HKDF-Extract(Derive-Secret(Early, "derived", ""), (EC)DHE)`.
`ecdheSecret` is the group-specific shared secret; `emptyHash` is the selected hash of the empty
string (the transcript hash used by the "derived" step). -/
def handshakeSecretFor (hash : Hash) (early ecdheSecret emptyHash : ByteArray) : ByteArray :=
  hash.extract (deriveSecretFor hash early "derived" emptyHash) ecdheSecret

/-- Master Secret = `HKDF-Extract(Derive-Secret(Handshake, "derived", ""), 0)`. -/
def masterSecretFor (hash : Hash) (handshake emptyHash : ByteArray) : ByteArray :=
  hash.extract (deriveSecretFor hash handshake "derived" emptyHash) (zerosFor hash)

/-- RFC 8446 §7.1 `opaque label<7..255>` maximum bare label length after
prepending `"tls13 "` (6 bytes). -/
@[expose] def maxExporterLabelBytes : Nat := 249

/-- RFC 5869 §2.3 maximum HKDF-Expand output length (`255 * Hash.length`). -/
@[expose] def maxExporterLength (hash : Hash) : Nat := 255 * hash.length

/-- RFC 5705 §4 / RFC 8446 §7.1 exporter label check: 1..249 printable ASCII
bytes (excluding empty labels, non-ASCII, and embedded NULs so the label
matches `opaque label<7..255>` and OpenSSL's `strlen(label)`). -/
@[expose] def validExporterLabel (label : String) : Bool :=
  let bytes := label.toUTF8
  decide (1 ≤ bytes.size) && decide (bytes.size ≤ maxExporterLabelBytes) &&
    bytes.data.all fun b => decide (0x20 ≤ b.toNat) && decide (b.toNat ≤ 0x7e)

/-- Checked RFC 8446 §7.5 `TLS-Exporter(label, context_value, key_length)`:
`HKDF-Expand-Label(Derive-Secret(Secret, label, ""), "exporter",
Hash(context_value), key_length)`, where `Secret` is the exporter master secret
(`"exp master"`). `emptyHash` is the selected hash of the empty string and
`contextHash` the selected hash of the context value. In TLS 1.3 an absent
context is the same as an empty one (RFC 8446 §7.5), which is what OpenSSL's
`SSL_export_keying_material(..., use_context = 0)` computes.

Validates secret/digest widths, label format, output length, and the
intermediate and final HKDF output widths so a native misuse sentinel cannot
silently expand an empty intermediate secret. -/
def exporterFor (hash : Hash) (exporterMasterSecret : ByteArray) (label : String)
    (emptyHash contextHash : ByteArray) (length : Nat) : Except String ByteArray := do
  unless exporterMasterSecret.size == hash.length do
    throw s!"exporter master secret must be {hash.length} bytes, got {exporterMasterSecret.size}"
  unless validExporterLabel label do
    throw s!"exporter label must be 1..{maxExporterLabelBytes} printable ASCII bytes"
  unless emptyHash.size == hash.length do
    throw s!"empty transcript hash must be {hash.length} bytes, got {emptyHash.size}"
  unless contextHash.size == hash.length do
    throw s!"context hash must be {hash.length} bytes, got {contextHash.size}"
  unless length ≤ maxExporterLength hash do
    throw s!"length {length} exceeds HKDF-Expand's {maxExporterLength hash} bytes"
  let derived := deriveSecretFor hash exporterMasterSecret label emptyHash
  unless derived.size == hash.length do
    throw "exporter intermediate secret derivation failed"
  let out := expandLabelFor hash derived "exporter" contextHash length
  unless out.size == length do
    throw "exporter output expansion failed"
  pure out

/-! Compatibility API: the existing engine remains a SHA-256 specialization of
the shared executable definitions until suite negotiation is generalized. -/

def expandLabel (secret : ByteArray) (label : String) (context : ByteArray)
    (length : Nat) : ByteArray := expandLabelFor .sha256 secret label context length

def deriveSecret (secret : ByteArray) (label : String) (transcriptHash : ByteArray) : ByteArray :=
  deriveSecretFor .sha256 secret label transcriptHash

def earlySecret (psk : ByteArray := zeros) : ByteArray := earlySecretFor .sha256 psk

def handshakeSecret (early ecdheSecret emptyHash : ByteArray) : ByteArray :=
  handshakeSecretFor .sha256 early ecdheSecret emptyHash

def masterSecret (handshake emptyHash : ByteArray) : ByteArray :=
  masterSecretFor .sha256 handshake emptyHash

end KeySchedule
end TLS13
