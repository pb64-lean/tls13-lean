module

public import HaclStar.Sha256

public section

/-! Exact ML-KEM-768 boundaries. Production calls consume explicit caller-owned
entropy. Public polynomial decoding is executable Lean; native arithmetic,
FIPS-202, private-key hash checking and implicit rejection remain trust
boundaries. The native implementation never obtains randomness itself. -/

namespace HaclStar.MLKEM768

def seedBytes : Nat := 64
def coinsBytes : Nat := 32
def publicKeyBytes : Nat := 1184
def privateKeyBytes : Nat := 2400
def ciphertextBytes : Nat := 1088
def sharedSecretBytes : Nat := 32

structure KeyPair where
  publicKey : ByteArray
  privateKey : ByteArray
  deriving BEq

structure Encapsulation where
  ciphertext : ByteArray
  sharedSecret : ByteArray
  deriving BEq

/-- Two twelve-bit coefficients occupy each three-byte public-key block. -/
def coefficientPair (publicKey : ByteArray) (index : Nat) : Nat × Nat :=
  let offset := 3 * index
  let b0 := publicKey[offset]!.toNat
  let b1 := publicKey[offset+1]!.toNat
  let b2 := publicKey[offset+2]!.toNat
  (b0 + (b1 % 16) * 256, b1 / 16 + b2 * 16)

def coefficientsCanonical (publicKey : ByteArray) : Bool :=
  (Array.range 384).all fun i =>
    let pair := coefficientPair publicKey i
    pair.1 < 3329 && pair.2 < 3329

def validPublicKey (publicKey : ByteArray) : Bool :=
  publicKey.size == publicKeyBytes && coefficientsCanonical publicKey

namespace Native

@[extern "tls13_mlkem768_keygen"]
opaque keygen (seed : @& ByteArray) : Option KeyPair

@[extern "tls13_mlkem768_encapsulate"]
opaque encapsulate (publicKey coins : @& ByteArray) : Option Encapsulation

@[extern "tls13_mlkem768_decapsulate"]
opaque decapsulate (privateKey ciphertext : @& ByteArray) : Option ByteArray

end Native

def keygen (seed : ByteArray) : Option KeyPair :=
  if seed.size == seedBytes then
    (Native.keygen seed).bind fun pair =>
      if validPublicKey pair.publicKey && pair.privateKey.size == privateKeyBytes then some pair
      else none
  else none

def encapsulate (publicKey coins : ByteArray) : Option Encapsulation :=
  if validPublicKey publicKey && coins.size == coinsBytes then
    (Native.encapsulate publicKey coins).bind fun output =>
      if output.ciphertext.size == ciphertextBytes && output.sharedSecret.size == sharedSecretBytes then
        some output
      else none
  else none

def decapsulate (privateKey ciphertext : ByteArray) : Option ByteArray :=
  if privateKey.size == privateKeyBytes && ciphertext.size == ciphertextBytes then
    (Native.decapsulate privateKey ciphertext).bind fun secret =>
      if secret.size == sharedSecretBytes then some secret else none
  else none

theorem validPublicKey_width {publicKey : ByteArray}
    (valid : validPublicKey publicKey = true) : publicKey.size = publicKeyBytes :=
  eq_of_beq (Bool.and_eq_true_iff.mp valid).1

theorem validPublicKey_coefficients {publicKey : ByteArray}
    (valid : validPublicKey publicKey = true) :
    ∀ index, index < 384 → (coefficientPair publicKey index).1 < 3329 ∧
      (coefficientPair publicKey index).2 < 3329 := by
  have canonical := (Bool.and_eq_true_iff.mp valid).2
  simp only [coefficientsCanonical, Array.all_eq_true] at canonical
  intro index bounded
  have checks := canonical index (by simpa using bounded)
  simpa only [Array.getElem_range, Bool.and_eq_true, decide_eq_true_eq] using checks

theorem keygen_source {seed : ByteArray} {pair : KeyPair}
    (generated : keygen seed = some pair) :
    seed.size = seedBytes ∧ validPublicKey pair.publicKey = true ∧
      Native.keygen seed = some pair := by
  unfold keygen at generated
  split at generated
  · rename_i seedChecked
    obtain ⟨output, source, selected⟩ := Option.bind_eq_some_iff.mp generated
    split at selected
    · rename_i checked
      cases selected
      exact ⟨eq_of_beq seedChecked, (Bool.and_eq_true_iff.mp checked).1, source⟩
    · cases selected
  · cases generated

theorem keygen_widths {seed : ByteArray} {pair : KeyPair}
    (generated : keygen seed = some pair) :
    pair.publicKey.size = publicKeyBytes ∧ pair.privateKey.size = privateKeyBytes := by
  have publicWidth := validPublicKey_width (keygen_source generated).2.1
  unfold keygen at generated
  split at generated
  · obtain ⟨output, _, selected⟩ := Option.bind_eq_some_iff.mp generated
    split at selected
    · rename_i checked
      cases selected
      exact ⟨publicWidth, eq_of_beq (Bool.and_eq_true_iff.mp checked).2⟩
    · cases selected
  · cases generated

theorem encapsulate_source {publicKey coins : ByteArray} {output : Encapsulation}
    (encapsulated : encapsulate publicKey coins = some output) :
    validPublicKey publicKey = true ∧ coins.size = coinsBytes ∧
      Native.encapsulate publicKey coins = some output := by
  unfold encapsulate at encapsulated
  split at encapsulated
  · rename_i guarded
    obtain ⟨value, source, selected⟩ := Option.bind_eq_some_iff.mp encapsulated
    split at selected
    · cases selected
      exact ⟨(Bool.and_eq_true_iff.mp guarded).1,
        eq_of_beq (Bool.and_eq_true_iff.mp guarded).2, source⟩
    · cases selected
  · cases encapsulated

theorem encapsulate_widths {publicKey coins : ByteArray} {output : Encapsulation}
    (encapsulated : encapsulate publicKey coins = some output) :
    output.ciphertext.size = ciphertextBytes ∧ output.sharedSecret.size = sharedSecretBytes := by
  unfold encapsulate at encapsulated
  split at encapsulated
  · obtain ⟨value, _, selected⟩ := Option.bind_eq_some_iff.mp encapsulated
    split at selected
    · rename_i checked
      cases selected
      exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp checked).1,
        eq_of_beq (Bool.and_eq_true_iff.mp checked).2⟩
    · cases selected
  · cases encapsulated

theorem decapsulate_source {privateKey ciphertext secret : ByteArray}
    (decapsulated : decapsulate privateKey ciphertext = some secret) :
    privateKey.size = privateKeyBytes ∧ ciphertext.size = ciphertextBytes ∧
      Native.decapsulate privateKey ciphertext = some secret := by
  unfold decapsulate at decapsulated
  split at decapsulated
  · rename_i guarded
    obtain ⟨value, source, selected⟩ := Option.bind_eq_some_iff.mp decapsulated
    split at selected
    · cases selected
      exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp guarded).1,
        eq_of_beq (Bool.and_eq_true_iff.mp guarded).2, source⟩
    · cases selected
  · cases decapsulated

theorem decapsulate_width {privateKey ciphertext secret : ByteArray}
    (decapsulated : decapsulate privateKey ciphertext = some secret) :
    secret.size = sharedSecretBytes := by
  unfold decapsulate at decapsulated
  split at decapsulated
  · obtain ⟨value, _, selected⟩ := Option.bind_eq_some_iff.mp decapsulated
    split at selected
    · cases selected
      exact eq_of_beq (by assumption)
    · cases selected
  · cases decapsulated

end HaclStar.MLKEM768
