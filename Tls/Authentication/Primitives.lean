module

public import HaclStar.Model
public import Tls.CipherSuite
import all Tls.CipherSuite
import all TLS13.KeySchedule

public section

namespace HaclStar.Model

def hashFor (model : Model) : TLS13.KeySchedule.Hash → ByteArray → ByteArray
  | .sha256 => model.sha256
  | .sha384 => model.sha384

def hmacFor (model : Model) : TLS13.KeySchedule.Hash → ByteArray → ByteArray → ByteArray
  | .sha256 => model.hmac
  | .sha384 => model.hmac384

def extractFor (model : Model) : TLS13.KeySchedule.Hash → ByteArray → ByteArray → ByteArray
  | .sha256 => model.extract
  | .sha384 => model.extract384

def expandFor (model : Model) : TLS13.KeySchedule.Hash → ByteArray → ByteArray → UInt32 → ByteArray
  | .sha256 => model.expand
  | .sha384 => model.expand384

def encryptFor (model : Model) : Tls.CipherSuite → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray
  | .chacha20Poly1305Sha256 => Tls.CipherSuite.boundedEncrypt model.encrypt
  | .aes128GcmSha256 => model.aesEncrypt .aes128
  | .aes256GcmSha384 => model.aesEncrypt .aes256

def decryptFor (model : Model) : Tls.CipherSuite → ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray
  | .chacha20Poly1305Sha256 => Tls.CipherSuite.boundedDecrypt model.decrypt
  | .aes128GcmSha256 => model.aesDecrypt .aes128
  | .aes256GcmSha384 => model.aesDecrypt .aes256

theorem hashFor_corresponds {model : Model} (ffi : model.Corresponds) (hash) :
    model.hashFor hash = hash.digest := by cases hash <;> simp [hashFor, TLS13.KeySchedule.Hash.digest, ffi.sha256, ffi.sha384]

theorem hmacFor_corresponds {model : Model} (ffi : model.Corresponds) (hash) :
    model.hmacFor hash = hash.hmac := by cases hash <;> simp [hmacFor, TLS13.KeySchedule.Hash.hmac, ffi.hmac, ffi.hmac384]

theorem extractFor_corresponds {model : Model} (ffi : model.Corresponds) (hash) :
    model.extractFor hash = hash.extract := by cases hash <;> simp [extractFor, TLS13.KeySchedule.Hash.extract, ffi.extract, ffi.extract384]

theorem expandFor_corresponds {model : Model} (ffi : model.Corresponds) (hash) :
    model.expandFor hash = hash.expand := by cases hash <;> simp [expandFor, TLS13.KeySchedule.Hash.expand, ffi.expand, ffi.expand384]

theorem encryptFor_corresponds {model : Model} (ffi : model.Corresponds) (suite) :
    model.encryptFor suite = suite.encrypt := by cases suite <;> simp [encryptFor, Tls.CipherSuite.encrypt, ffi.encrypt, ffi.aesEncrypt]

theorem decryptFor_corresponds {model : Model} (ffi : model.Corresponds) (suite) :
    model.decryptFor suite = suite.decrypt := by cases suite <;> simp [decryptFor, Tls.CipherSuite.decrypt, ffi.decrypt, ffi.aesDecrypt]

end HaclStar.Model
