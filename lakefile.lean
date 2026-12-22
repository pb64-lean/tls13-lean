import Lake
open Lake DSL

package «tls13-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]
  moreLinkArgs := if System.Platform.isOSX then #[] else #["-pthread"]

require «lean-common-utils» from git
  "https://github.com/pb64-lean/lean-common-utils.git" @ "1127e3438dcabe2920224714008a75466d5ea123"

-- Lake links an extern_lib into executables in this package and its dependents.
@[default_target]
extern_lib tls13_native pkg := do
  let lib := pkg.staticLibDir / nameToStaticLib "tls13_native"
  let buildScript := pkg.dir / "scripts/build_lake_native.sh"
  let patch := pkg.dir / "third_party/hacl/sha_ni.patch"
  -- Keep the shim inputs in sync with HaclStar/BUILD.bazel and the build script.
  let shimFiles := #[
    "aes_gcm_shim.c", "hacl_shim.c", "mlkem_shim.c",
    "nist_ec_curve.h", "nist_ec_params.h", "nist_ec_scalar.h", "nist_ec_shim.c",
    "pbkdf2_shim.c", "random_shim.c", "rsa_shim.c", "signature_shim.c", "tcp_shim.c"
  ]
  Job.async do
    for path in [buildScript, patch] do
      addTrace (← computeTrace (TextFilePath.mk path))
    addPureTrace shimFiles "shim files"
    for file in shimFiles do
      addTrace (← computeTrace (TextFilePath.mk (pkg.dir / "HaclStar/shim" / file)))
    addLeanTrace
    -- Nix and Elan can ship different runtime headers for the same Lean commit.
    let leanInclude ← getLeanIncludeDir
    addPureTrace leanInclude.toString "Lean include directory"
    for file in ["lean/lean.h", "lean/config.h", "lean/version.h"] do
      addTrace (← computeTrace (TextFilePath.mk (leanInclude / file)))
    let mimalloc := leanInclude / "lean/mimalloc.h"
    if ← mimalloc.pathExists then
      addTrace (← computeTrace (TextFilePath.mk mimalloc))
    -- Lean's target triple can be empty. Trace the host used by the script.
    addPureTrace (← captureProc { cmd := "uname", args := #["-sm"] }) "host"
    for name in ["TLS13_FORCE_SCALAR", "CC", "AR", "MACOSX_DEPLOYMENT_TARGET"] do
      addPureTrace ((← IO.getEnv name).getD "") name
    buildFileUnlessUpToDate' lib do
      proc {
        cmd := "bash"
        args := #[buildScript.toString, lib.toString, leanInclude.toString,
                  (pkg.buildDir / "third_party").toString]
      }
    return lib

@[default_target]
lean_lib HaclStar where
  globs := #[`HaclStar.+]

@[default_target]
lean_lib TLS13 where
  globs := #[`TLS13.+]

@[default_target]
lean_lib Tls where
  globs := #[`Tls.+]

input_file smokeCert where
  path := "Test/Fixtures/Tls/server_cert.pem"
  text := true

lean_exe «tls13-lake-smoke» where
  root := `Test.LakeSmoke
  needs := #[smokeCert]

lean_exe «tls13-external-client» where
  root := `Test.TlsExternalClient

lean_exe «tls13-external-server» where
  root := `Test.TlsExternalServer
  needs := #[smokeCert]
