module

public import HaclStar.Aead
public import HaclStar.AesGcm
public import TLS13.KeySchedule

public section
namespace Tls

/-- The TLS 1.3 record/hash combinations supported by the executable engine.
Key-exchange group and certificate-signature scheme are independent choices. -/
inductive CipherSuite where
  | chacha20Poly1305Sha256
  | aes128GcmSha256
  | aes256GcmSha384
  deriving Repr, BEq, DecidableEq, Inhabited

namespace CipherSuite

@[expose] def code : CipherSuite → UInt16
  | .chacha20Poly1305Sha256 => 0x1303
  | .aes128GcmSha256 => 0x1301
  | .aes256GcmSha384 => 0x1302

@[expose] def ofCode? : UInt16 → Option CipherSuite
  | 0x1303 => some .chacha20Poly1305Sha256
  | 0x1301 => some .aes128GcmSha256
  | 0x1302 => some .aes256GcmSha384
  | _ => none

@[expose] def hash : CipherSuite → TLS13.KeySchedule.Hash
  | .aes256GcmSha384 => .sha384
  | _ => .sha256

@[expose] def keyLength : CipherSuite → Nat
  | .aes128GcmSha256 => 16
  | _ => 32

def all : List CipherSuite := [.chacha20Poly1305Sha256, .aes128GcmSha256, .aes256GcmSha384]

-- Apply the TLS AES-GCM plaintext and ciphertext limits to ChaCha as well.
-- Record enforces the tighter wire and content limits.
def boundedEncrypt (encrypt : ByteArray → ByteArray → ByteArray → ByteArray → ByteArray)
    (key nonce aad plaintext : ByteArray) : ByteArray :=
  if plaintext.size > HaclStar.AesGcm.maxPlaintextBytes then .empty
  else encrypt key nonce aad plaintext

def boundedDecrypt (decrypt : ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray)
    (key nonce aad ciphertext : ByteArray) : Option ByteArray :=
  if ciphertext.size > HaclStar.AesGcm.maxPlaintextBytes + HaclStar.AesGcm.tagBytes then none
  else decrypt key nonce aad ciphertext

def encrypt : CipherSuite → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray
  | .chacha20Poly1305Sha256 => boundedEncrypt HaclStar.ChaCha20Poly1305.encrypt
  | .aes128GcmSha256 => HaclStar.AesGcm.encrypt .aes128
  | .aes256GcmSha384 => HaclStar.AesGcm.encrypt .aes256

def decrypt : CipherSuite → ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray
  | .chacha20Poly1305Sha256 => boundedDecrypt HaclStar.ChaCha20Poly1305.decrypt
  | .aes128GcmSha256 => HaclStar.AesGcm.decrypt .aes128
  | .aes256GcmSha384 => HaclStar.AesGcm.decrypt .aes256

/-- Go 1.24's first-known-cipher hint includes its TLS 1.0–1.2 registry. The
static-RSA GCM suites are known but deliberately absent from its AES hint map.
These identifiers affect preference only; this engine never negotiates TLS 1.2. -/
def knownCode (code : UInt16) : Bool :=
  [0xcca8,0xcca9,0xc02f,0xc02b,0xc030,0xc02c,0xc027,0xc013,0xc023,0xc009,
   0xc014,0xc00a,0x009c,0x009d,0x003c,0x002f,0x0035,0xc012,0x000a,0x0005,
   0xc011,0xc007,0x1301,0x1302,0x1303].contains code

def aesHint (code : UInt16) : Bool :=
  [0xc02f,0xc030,0xc02b,0xc02c,0x1301,0x1302].contains code

def aesPreferred (offered : Array UInt16) : Bool :=
  (offered.find? knownCode).any aesHint

def preference (hardware : Bool) (offered : Array UInt16) : List CipherSuite :=
  if hardware && aesPreferred offered then
    [.aes128GcmSha256,.aes256GcmSha384,.chacha20Poly1305Sha256]
  else all

def select (hardware : Bool) (supported : List CipherSuite) (offered : Array UInt16) :
    Option CipherSuite :=
  (preference hardware offered).find? fun suite =>
    supported.contains suite && offered.contains suite.code

end CipherSuite
end Tls
