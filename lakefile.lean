import Lake
open Lake DSL System

/-!
Optional Lake build, next to Bazel. Bazel stays the authoritative build: it is
hermetic, runs the exact proof-assurance audits (`lean_assurance_test`), and on
x86_64 links the Vale SHA-NI and AES-GCM assembly.

This file lets a Lake project depend on tls13-lean directly. It downloads the
same source archives `MODULE.bazel` pins, checks each against the same SHA-256,
compiles the portable C units its `third_party/*/*.BUILD` overlays list and the
`HaclStar/shim` FFI shims with the system C compiler (`cc`), and links them as
one `extern_lib`. It is the portable scalar configuration only: no Vale
assembly, so no `third_party/hacl/sha_ni.patch` (which only touches the SHA-NI
path) and the BearSSL constant-time AES-GCM, as Bazel's
`--define tls13_force_scalar=true` and its non-x86_64 builds use.

Needs `curl`, `tar`, `sha256sum` (or `shasum`) and `cc` on `PATH`.
`lake build` builds the libraries; `lake test` builds and runs the tests of
`Test/BUILD.bazel` from the package root, with the same fixture arguments.
-/

package «tls13-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]

/-! ## Pinned C sources (keep in step with `MODULE.bazel`) -/

/-- One `http_archive` of `MODULE.bazel`: its URL, SHA-256, `strip_prefix`, and
the directories under that prefix this build needs. -/
structure Archive where
  name : String
  url : String
  sha256 : String
  stripPrefix : String
  members : Array String

def hacl : Archive where
  name := "hacl"
  url := "https://github.com/hacl-star/hacl-star/archive/504c2987452f87fe44bce9b9f12e19d6e051761f.tar.gz"
  sha256 := "e32f7add802f44e12c3f347824ddfd074abfe5cd5ccb291a942786a8c36af52c"
  stripPrefix := "hacl-star-504c2987452f87fe44bce9b9f12e19d6e051761f/dist"
  members := #["gcc-compatible", "karamel"]

def bearssl : Archive where
  name := "bearssl"
  url := "https://bearssl.org/bearssl-0.6.tar.gz"
  sha256 := "6705bba1714961b41a728dfc5debbe348d2966c117649392f8c8139efc83ff14"
  stripPrefix := "bearssl-0.6"
  members := #["inc", "src"]

def fiatCrypto : Archive where
  name := "fiat_crypto"
  url := "https://github.com/mit-plv/fiat-crypto/archive/5899c99a657329d6453530345e23d5898f96dcf4.tar.gz"
  sha256 := "58d17a4f6ccca725b2b0808e80e04b8ac231d017e10a923279ebe683be6f5d4e"
  stripPrefix := "fiat-crypto-5899c99a657329d6453530345e23d5898f96dcf4"
  members := #["fiat-c/src"]

def mlkemNative : Archive where
  name := "mlkem_native"
  url := "https://github.com/pq-code-package/mlkem-native/archive/d1b2fe782888bdb761a50336012923180be7f502.tar.gz"
  sha256 := "7c7a10464ba3c62d5657a70da495539ab7f28e464cff80eb9d8173e2bc91c4d3"
  stripPrefix := "mlkem-native-d1b2fe782888bdb761a50336012923180be7f502"
  members := #["mlkem"]

def sha256Of (file : FilePath) : LogIO String := do
  let out ← match ← captureProc? { cmd := "sha256sum", args := #[file.toString] } with
    | some out => pure out
    | none => captureProc { cmd := "shasum", args := #["-a", "256", file.toString] }
  return (out.splitOn " ").headD ""

/-- Download `archive`, check its SHA-256, and unpack its `members` (with
`stripPrefix` removed) under the build directory, once. Returns that directory. -/
def unpack (pkg : Package) (archive : Archive) : FetchM (Job FilePath) := Job.async do
  let root := pkg.buildDir / "vendor"
  let dir := root / s!"{archive.name}-{archive.sha256.take 16}"
  let stamp := dir / ".complete"
  addPureTrace archive.sha256 s!"{archive.name} sha256"
  unless (← stamp.pathExists) do
    IO.FS.createDirAll root
    let file := root / s!"{archive.name}.tar.gz"
    logInfo s!"downloading {archive.url}"
    download archive.url file
    let got ← sha256Of file
    unless got == archive.sha256 do
      IO.FS.removeFile file
      error s!"{archive.url}: SHA-256 is {got}, expected {archive.sha256}"
    if ← dir.pathExists then IO.FS.removeDirAll dir
    IO.FS.createDirAll dir
    let depth := (archive.stripPrefix.splitOn "/").length
    proc (quiet := true) {
      cmd := "tar"
      args := #["-xzf", file.toString, "-C", dir.toString,
        s!"--strip-components={depth}"] ++
        archive.members.map (s!"{archive.stripPrefix}/" ++ ·)
    }
    IO.FS.removeFile file
    IO.FS.writeFile stamp archive.sha256
  return dir

/-! ## The native library -/

/-- `third_party/hacl/hacl.BUILD`, without the Vale assembly. -/
def haclSources : Array String := #[
  "Hacl_Hash_SHA2", "Hacl_HMAC", "Hacl_HKDF", "Hacl_Curve25519_51", "Hacl_Ed25519",
  "Hacl_P256", "Hacl_AEAD_Chacha20Poly1305", "Hacl_Chacha20", "Hacl_MAC_Poly1305",
  "Hacl_Bignum", "Hacl_Bignum64",
  -- The hash family pulled in by `Hacl_HMAC`'s agile core.
  "Hacl_Hash_Blake2b", "Hacl_Hash_Blake2s", "Hacl_Hash_MD5", "Hacl_Hash_SHA1",
  "Hacl_Hash_SHA3", "Lib_Memzero0"]

/-- `third_party/bearssl/bearssl.BUILD`. -/
def bearsslSources : Array String := #[
  "aead/gcm", "codec/dec32le", "codec/enc32le", "hash/ghash_ctmul64",
  "symcipher/aes_ct64", "symcipher/aes_ct64_ctr", "symcipher/aes_ct64_enc"]

/-- The `srcs` of `//HaclStar:hacl_shim`. -/
def shimSources : Array String := #[
  "aes_gcm_shim", "hacl_shim", "mlkem_shim", "nist_ec_shim", "pbkdf2_shim",
  "rsa_shim", "signature_shim"]

def haclIncludes (dir : FilePath) : Array String :=
  #["-I", (dir / "gcc-compatible").toString,
    "-I", (dir / "karamel" / "include").toString,
    "-I", (dir / "karamel" / "krmllib" / "dist" / "minimal").toString]

/-- The `defines` of `third_party/mlkem_native/mlkem_native.BUILD`, which Bazel
also passes to the shim that includes `mlkem_native.h`. -/
def mlkemDefines : Array String :=
  #["-DMLK_CONFIG_PARAMETER_SET=768", "-DMLK_CONFIG_NAMESPACE_PREFIX=tls13_mlkem768",
    "-DMLK_CONFIG_NO_RANDOMIZED_API"]

def objectFlags : Array String := #["-O2", "-fPIC"]

def compile (pkg : Package) (dirJob : Job FilePath) (group : String) (name : String)
    (source : FilePath → FilePath) (flags : FilePath → Array String) :
    FetchM (Job FilePath) :=
  dirJob.bindM fun dir => do
    let src ← inputTextFile (source dir)
    buildO (pkg.buildDir / "c" / group / s!"{name.replace "/" "_"}.o") src
      (flags dir) objectFlags

@[default_target]
extern_lib tls13native pkg := do
  let haclDir ← unpack pkg hacl
  let bearsslDir ← unpack pkg bearssl
  let fiatDir ← unpack pkg fiatCrypto
  let mlkemDir ← unpack pkg mlkemNative
  let leanInclude := (← getLeanIncludeDir).toString
  let haclObjs ← haclSources.mapM fun name =>
    compile pkg haclDir "hacl" name (· / "gcc-compatible" / s!"{name}.c") fun dir =>
      haclIncludes dir ++ #["-Wno-unused-parameter", "-Wno-unused-but-set-variable"]
  let bearsslObjs ← bearsslSources.mapM fun name =>
    compile pkg bearsslDir "bearssl" name (· / "src" / s!"{name}.c") fun dir =>
      #["-I", (dir / "inc").toString, "-I", (dir / "src").toString]
  let mlkemObjs ← #["mlkem_native"].mapM fun name =>
    compile pkg mlkemDir "mlkem" name (· / "mlkem" / s!"{name}.c") fun dir =>
      #["-std=c90", "-Wall", "-Wextra", "-I", (dir / "mlkem").toString] ++ mlkemDefines
  let includes : Job (Array String) :=
    haclDir.zipWith (fun h (b, f, m) => haclIncludes h ++
        #["-I", (b / "inc").toString, "-I", (b / "src").toString,
          "-I", (f / "fiat-c" / "src").toString, "-I", (m / "mlkem").toString])
      (bearsslDir.zipWith (·, ·) (fiatDir.zipWith (·, ·) mlkemDir))
  let shimObjs ← shimSources.mapM fun name =>
    includes.bindM fun incs => do
      let src ← inputTextFile (pkg.dir / "HaclStar" / "shim" / s!"{name}.c")
      buildO (pkg.buildDir / "c" / "shim" / s!"{name}.o") src
        (incs ++ #["-I", leanInclude])
        (objectFlags ++ #["-std=gnu11", "-Wall", "-Wextra", "-Werror"] ++ mlkemDefines)
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "tls13native")
    (haclObjs ++ bearsslObjs ++ mlkemObjs ++ shimObjs)

/-! ## Lean libraries -/

@[default_target]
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

@[default_target]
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

@[default_target]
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

/-! ## Tests

The `lean_test` targets of `Test/BUILD.bazel`, one executable each, with the
same fixture arguments. They read fixtures relative to the working directory,
so `lake test` runs them from the package root. -/

lean_exe tls_session_test where root := `Test.TlsSessionTest
lean_exe exporter_test where root := `Test.ExporterTest
lean_exe tls_mlkem_primitive_test where root := `Test.TlsMlkemPrimitiveTest
lean_exe tls_ecdh_primitive_test where root := `Test.TlsEcdhPrimitiveTest
lean_exe tls_key_exchange_test where root := `Test.TlsKeyExchangeTest
lean_exe tls_p224_test where root := `Test.TlsP224Test
lean_exe tls_p224_primitive_test where root := `Test.TlsP224PrimitiveTest
lean_exe tls_ecdsa_test where root := `Test.TlsEcdsaTest
lean_exe tls_rsa_test where root := `Test.TlsRsaTest
lean_exe tls_signing_test where root := `Test.TlsSigningTest
lean_exe workload_identity_test where root := `Test.WorkloadIdentityTest
lean_exe hacl_kat_test where root := `Test.HaclKat
lean_exe tls_handshake_test where root := `Test.TlsHandshakeTest
lean_exe tls_cipher_suite_test where root := `Test.TlsCipherSuiteTest
lean_exe tls_record_test where root := `Test.TlsRecordTest
lean_exe tls_server_interop_test where root := `Test.TlsServerInteropTest
lean_exe x509_der_test where root := `Test.X509DerTest
lean_exe x509_hostname_test where root := `Test.X509HostnameTest
lean_exe x509_certificate_test where root := `Test.X509CertificateTest
lean_exe x509_channel_binding_test where root := `Test.X509ChannelBindingTest
lean_exe x509_chain_test where root := `Test.X509ChainTest
lean_exe x509_signature_test where root := `Test.X509SignatureTest
lean_exe tls_peer_certificate_test where root := `Test.TlsPeerCertificateTest
lean_exe peer_ip_test where root := `Test.PeerIPTest
lean_exe peer_uri_test where root := `Test.PeerURITest
lean_exe peer_trust_test where root := `Test.PeerTrustTest
lean_exe peer_policies_test where root := `Test.PeerPoliciesTest
lean_exe aes_gcm_test where root := `Test.AesGcmTest
lean_exe rsa_test where root := `Test.RsaTest
lean_exe nist_ec_test where root := `Test.NistEcTest
lean_exe mlkem768_test where root := `Test.Mlkem768Test
lean_exe pbkdf2_test where root := `Test.Pbkdf2Test

/-- The manual loopback server of `//Test:tls_external_server`. -/
lean_exe tls_external_server where root := `Test.TlsExternalServer

/-- The one-shot client of `//Test:tls_external_client`, which
`Test/interop/client_interop_test.sh` runs against `openssl s_server`. -/
lean_exe tls_external_client where root := `Test.TlsExternalClient

/-- Each test executable and its arguments, as in `Test/BUILD.bazel`. -/
def tests : Array (String × Array String) := #[
  ("tls_session_test", #["Test/Fixtures/Tls/server_cert.pem"]),
  ("exporter_test", #["Test/Fixtures/Exporter/openssl-exporter.txt", "Test/Fixtures/Exporter/openssl-exporter-sha384.txt", "Test/Fixtures/Exporter/openssl-exporter-context.txt", "Test/Fixtures/Tls/server_cert.pem"]),
  ("tls_mlkem_primitive_test", #["Test/Fixtures/MLKEM/go-accumulated-100.bin"]),
  ("tls_ecdh_primitive_test", #[]),
  ("tls_key_exchange_test", #["Test/Fixtures/Tls/server_cert.pem"]),
  ("tls_p224_test", #["Test/Fixtures/ECDSA/p224.crt"]),
  ("tls_p224_primitive_test", #["Test/Fixtures/ECDSA/p224.crt"]),
  ("tls_ecdsa_test", #["Test/Fixtures/ECDSA/p384.crt"]),
  ("tls_rsa_test", #["Test/Fixtures/RSA/rsa2048.crt"]),
  ("tls_signing_test", #["Test/Fixtures/Certs/p256.crt"]),
  ("workload_identity_test", #[]),
  ("hacl_kat_test", #[]),
  ("tls_handshake_test", #[]),
  ("tls_cipher_suite_test", #[]),
  ("tls_record_test", #[]),
  ("tls_server_interop_test", #[]),
  ("x509_der_test", #[]),
  ("x509_hostname_test", #[]),
  ("x509_certificate_test", #[]),
  ("x509_channel_binding_test", #[]),
  ("x509_chain_test", #[]),
  ("x509_signature_test", #[]),
  ("tls_peer_certificate_test", #["Test/Fixtures/ECDSA/p224.crt"]),
  ("peer_ip_test", #[]),
  ("peer_uri_test", #["Test/Fixtures/URI/url-parse.tsv"]),
  ("peer_trust_test", #[]),
  ("peer_policies_test", #["Test/Fixtures/Policies/policy_root.pem"]),
  ("aes_gcm_test", #[]),
  ("rsa_test", #[]),
  ("nist_ec_test", #[]),
  ("mlkem768_test", #[]),
  ("pbkdf2_test", #[])]

/-- Build every test, then run each from the package root. There is no Vale
assembly in this build, so `aes_gcm_test` runs with `TLS13_TEST_FORCE_SCALAR=1`,
as under Bazel's `--define tls13_force_scalar=true`. -/
@[test_driver]
script test do
  let ws ← getWorkspace
  let mut exes := #[]
  for (name, args) in tests do
    let some exe := ws.findLeanExe? name.toName
      | IO.eprintln s!"no executable {name}"; return 1
    exes := exes.push (exe, args)
  let files ← runBuild do
    let jobs ← exes.mapM fun (exe, _) => exe.fetch
    return Job.collectArray jobs
  let mut failed := #[]
  for ((_, args), file) in exes.zip files, (name, _) in tests do
    let out ← IO.Process.output {
      cmd := file.toString, args
      env := #[("TLS13_TEST_FORCE_SCALAR", some "1")] }
    IO.print out.stdout
    IO.eprint out.stderr
    if out.exitCode == 0 then IO.println s!"PASS {name}"
    else
      IO.println s!"FAIL {name} (exit {out.exitCode})"
      failed := failed.push name
  if failed.isEmpty then
    IO.println s!"all {tests.size} tests passed"
    return 0
  IO.eprintln s!"{failed.size} of {tests.size} tests failed: {failed.toList}"
  return 1
