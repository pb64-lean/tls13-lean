import HaclStar.AesGcm
import HaclStar.Hex
import HaclStar.Sha256

open HaclStar HaclStar.AesGcm

-- The proof argument is erased, so this calls the C function with no arguments.
@[extern "tls13_aes_gcm_backend"]
private opaque backendProbe (_ : True) : UInt32

private def require (condition : Bool) (label : String) : IO Unit := do
  unless condition do throw (IO.userError label)

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private def pattern (n seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do out := out.push (UInt8.ofNat (seed + i * 29 + i / 256))
  return out

private def kat (id : Nat) (size : KeySize) (key nonce aad plain cipher : ByteArray)
    (tagHex : String) : IO Unit := do
  let sealed := cipher ++ Hex.decode! tagHex
  require ((«seal» size key nonce aad plain).toOption == some sealed) s!"GCM case {id} seal"
  require ((«open» size key nonce aad sealed).toOption == some plain) s!"GCM case {id} open"

-- AES-GCM as standardized by SP 800-38D. The case numbers are from Appendix B
-- of McGrew and Viega's revised GCM specification submitted to NIST.
private def knownAnswers : IO Unit := do
  let empty := ByteArray.empty
  let zeroIV := zeros 12
  kat 1 .aes128 (zeros 16) zeroIV empty empty empty "58e2fccefa7e3061367f1d57a4e7455a"
  kat 2 .aes128 (zeros 16) zeroIV empty (zeros 16)
    (Hex.decode! "0388dace60b6a392f328c2b971b2fe78") "ab6e47d42cec13bdf53a67b21257bddf"
  kat 13 .aes256 (zeros 32) zeroIV empty empty empty "530f8afbc74536b9a963b4f1c4cb738b"
  kat 14 .aes256 (zeros 32) zeroIV empty (zeros 16)
    (Hex.decode! "cea7403d4d606b6e074ec5d3baf39d18") "d0d1c8a799996bf0265b98b5d48ab919"

  let key := Hex.decode! "feffe9928665731c6d6a8f9467308308"
  let iv := Hex.decode! "cafebabefacedbaddecaf888"
  let aad := Hex.decode! "feedfacedeadbeeffeedfacedeadbeefabaddad2"
  let plain := Hex.decode! ("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
                            "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255")
  let cipher128 := Hex.decode! ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e2" ++
                                "1d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985")
  let cipher256 := Hex.decode! ("522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa" ++
                                "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662898015ad")
  kat 3 .aes128 key iv empty plain cipher128 "4d5c2af327cd64a62cf35abd2ba6fab4"
  kat 4 .aes128 key iv aad (plain.extract 0 60) (cipher128.extract 0 60)
    "5bc94fbc3221a5db94fae95ae7121a47"
  kat 15 .aes256 (key ++ key) iv empty plain cipher256 "b094dac5d93471bdec1a502270e3cc6c"
  kat 16 .aes256 (key ++ key) iv aad (plain.extract 0 60) (cipher256.extract 0 60)
    "76fc6ece0f4e1768cddf8853bb2d551b"

private def aadLengths : List Nat := [0, 1, 5, 13, 16, 17, 32, 100, 1024, 65535]

-- Each digest covers the concatenation of all ten ciphertext || tag values at
-- a given plaintext length. Generated independently with Python cryptography
-- (OpenSSL), using the pattern function and byte seeds in thresholdTests:
-- sha256(b''.join(AESGCM(key).encrypt(iv, pt, aad) for aad in aads)).hexdigest()
private def thresholdDigests : List (Nat × String × String) := [
  (0, "dff03fbd772eccdee39869b3a89d09ef17a22be854d07874fe148a62aabe4bdb",
   "2231a8bf77d8229949c471ecfdfb051c0958eefeb6a0c0b1f89de28a9487ce0f"),
  (1, "9ed5cc87a7fd728431b90a5fdc811faa5c076730b9464e285132286b574914d6",
   "192bebaf5dd47db94a219ddba9c759713a79db86a9f3bfbed490ab087d92631a"),
  (15, "8dc38b08f0efae7f6345bccdd5accd6386c443c00c3a732aaa290aef78cea578",
   "d8e98a4fd41a18c21d95b40c3496dc18941e0e7b4ee3911989809fb0e4d109ca"),
  (16, "2aee16d19253db50ea08186ca2cdda4fc9677be459cd29939efe4116a62aa885",
   "7b82e6a832f2d1dd4cb76ce3c5bd2f49b6afc807f9003ebda0716a2a768f127e"),
  (17, "30a7a7e0bbb0cafcf9eb4ec2e1243d1e318fb7fca07ead0446efbbccc2cc5052",
   "3d9167b6853b4427cbdce3f7219a6753f2448c1c2d411be25dd08440870a204b"),
  (95, "269b7e25585f927f2356c88d89be72286ae37a09611b90ec06b538a4c183d4d5",
   "c04d714428211000ce037dd803415cad696eb3f786b02f13502c15b348958708"),
  (96, "ba83fc3e628942caf340676730e2c5d83a0452fbf8bed6f9f6d96173780deba4",
   "eef40fec5946ec6768e226ff0295d79ef6b2256fc07856cd9dd2cc209bf75a3c"),
  (97, "0233da880bdc261126d690af2f31b927975af31b8b709ae0aad0202af837b0ae",
   "156587ab6ec448cd4a1b4650c0784ae37678812474c38a350406a3e9759fcef0"),
  (287, "0bad05db6ab1c6eb0cb340edb8a68159308274131b482c020d7041f63fc0cd6f",
   "39493062da404eff9bc43c814ff96fc321fec8532ab98b281021b5e7d85bc138"),
  (288, "3e99c90ea72884e893734a03084f22516a545aa522364c13971ea2fc4a67444a",
   "e2db445e200f5e4204340e0fb367b0b4ea8d3c82ef9577c9665d8f68eba30b30"),
  (289, "f5bd3e1c0816b48f5a0a501314f4b901fbec8cbdf7dfad0c6cba74a764c4dd12",
   "91a8f72e9471304a76159aa058a0face128ea435022fcf32e85eee766c3071a6"),
  (576, "78570fd619f142040a1635c8eeb7354574426e533046643ad690b3543ce93658",
   "5220319863d355e46b8509854e8b9745829a44d7122ef9fe1b1874b3c8d34e13"),
  (1024, "16b11eb937e6ed3b2fd13c49616eb06f118ecf0b3e4e1d8ecc45f12db4b6cce0",
   "2ba21cd960df1f0e8e314858bb8280ddccf237172760bb314534b5bf82c81034"),
  (4096, "14059fec1bf8a65783276d57c9f15f08fc7a48b8f8f2237f9a1fd4eb91ba3b0d",
   "089871ea089929d0ab47ea5e22daec232676ae07def90f3d513a4c7a337abe48"),
  (16640, "2c0222199d82fb7a37fc31d5b348515fa75f3bb63ffe34e4d65fc70d14cb1f89",
   "74fbfa59ecf87ff4e9ad018a3db4944d25f9c1ecd3dba3245343457bf59f42d7")]

private def thresholdTests (size : KeySize) : IO Unit := do
  let key := pattern size.bytes 3
  let iv := pattern 12 17
  let aads := aadLengths.map fun n => pattern n 53
  for (length, expected128, expected256) in thresholdDigests do
    let plain := pattern length 79
    let mut transcript := ByteArray.empty
    for aad in aads do
      let label := s!"{repr size} plaintext {length} AAD {aad.size}"
      let .ok sealed := «seal» size key iv aad plain
        | throw (IO.userError s!"{label} seal")
      require (decrypt size key iv aad sealed == some plain) s!"{label} open"
      transcript := transcript ++ sealed
    let digest := if size == .aes128 then expected128 else expected256
    require (sha256 transcript == Hex.decode! digest) s!"{repr size} plaintext {length} golden digest"

private def flipEachBit (input : ByteArray) (check : ByteArray → Nat → IO Unit) : IO Unit := do
  for i in [:input.size] do
    for bit in [:8] do
      check (input.set! i (input[i]! ^^^ (1 <<< bit.toUInt8))) (i * 8 + bit)

private def tamperTests (size : KeySize) : IO Unit := do
  let key := pattern size.bytes 7
  let iv := pattern 12 11
  let aad := pattern 17 13
  let plain := pattern 289 19
  let .ok sealed := «seal» size key iv aad plain | throw (IO.userError "tamper fixture seal")
  require (decrypt size key iv aad sealed == some plain) "tamper fixture open"
  let reject := fun (field : String) (bit : Nat) key' iv' aad' sealed' => do
    let .error .notAuthentic := «open» size key' iv' aad' sealed'
      | throw (IO.userError s!"{repr size} accepted changed {field} bit {bit}")
  flipEachBit key fun k bit => reject "key" bit k iv aad sealed
  flipEachBit iv fun n bit => reject "nonce" bit key n aad sealed
  flipEachBit aad fun a bit => reject "AAD" bit key iv a sealed
  flipEachBit sealed fun c bit => reject "ciphertext/tag" bit key iv aad c

private def invalidParameters (size : KeySize) : IO Unit := do
  let key := pattern size.bytes 3
  let iv := pattern 12 17
  let empty := ByteArray.empty
  let sealed := encrypt size key iv empty empty
  let rejectSeal := fun (label : String) k n a p => do
    require (rawSeal size.id k n a p).isEmpty s!"rawSeal accepted {label}"
    let .error .invalidParameters := «seal» size k n a p
      | throw (IO.userError s!"seal failed to reject {label} as invalid")
  let rejectOpen := fun (label : String) k n a c => do
    require (rawOpen size.id k n a c).isNone s!"rawOpen accepted {label}"
    let .error .invalidParameters := «open» size k n a c
      | throw (IO.userError s!"open failed to reject {label} as invalid")
  for k in [key.extract 0 (size.bytes - 1), key.push 0, zeros (48 - size.bytes)] do
    rejectSeal "key length" k iv empty empty
    rejectOpen "key length" k iv empty sealed
  for n in [iv.extract 0 11, iv.push 0] do
    rejectSeal "nonce length" key n empty empty
    rejectOpen "nonce length" key n empty sealed
  let longAad := zeros (maxAadBytes + 1)
  rejectSeal "AAD length" key iv longAad empty
  rejectOpen "AAD length" key iv longAad sealed
  rejectSeal "plaintext length" key iv empty (zeros (maxPlaintextBytes + 1))
  for c in [empty, zeros (tagBytes - 1), zeros (maxPlaintextBytes + tagBytes + 1)] do
    rejectOpen "ciphertext length" key iv empty c
  for id in [2, 255] do
    require (rawSeal id key iv empty empty).isEmpty s!"rawSeal accepted size id {id}"
    require (rawOpen id key iv empty sealed).isNone s!"rawOpen accepted size id {id}"

/-- Check the OS-reported usable x86 instruction sets independently of the
shim. Linux only exposes AVX in cpuinfo when the OS enables its saved state. -/
private def osSupportsVale : IO Bool := do
  if System.Platform.isLinux then
    let info ← IO.FS.readFile "/proc/cpuinfo"
    let some flags := (info.splitOn "\n").find? (·.startsWith "flags")
      | return false -- Linux arm64 reports Features instead.
    let words := flags.splitOn " "
    return ["aes", "pclmulqdq", "ssse3", "sse", "sse2", "sse4_1", "movbe", "avx", "xsave"].all words.contains
  if System.Platform.isOSX then
    let info ← IO.Process.output {cmd := "/usr/sbin/sysctl", args := #["-n", "machdep.cpu.features"]}
    if info.exitCode != 0 then return false -- arm64 has no machdep.cpu.features.
    let words := info.stdout.trimAscii.toString.splitOn " "
    return ["AES", "PCLMULQDQ", "SSSE3", "SSE", "SSE2", "SSE4.1", "MOVBE", "AVX1.0", "OSXSAVE"].all words.contains
  return false

def main : IO Unit := do
  let features ← hardwareFeatures
  require (features < 16) "unexpected hardwareFeatures bits"
  let backend := backendProbe trivial
  let usable ← osSupportsVale
  let forced := (← IO.getEnv "TLS13_TEST_FORCE_SCALAR") == some "1"
  let expected : UInt32 := if usable && !forced then 1 else 0
  require (backend == expected) s!"AES-GCM backend {backend}, expected {expected}"
  if usable then require (features == 15) s!"x86 hardwareFeatures mask {features}, expected 15"
  knownAnswers
  for size in [KeySize.aes128, .aes256] do
    thresholdTests size
    tamperTests size
    invalidParameters size
  IO.println s!"AES-GCM passed with backend {backend} and hardwareFeatures {features}"
