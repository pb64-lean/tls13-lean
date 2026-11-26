# Lean, Std, Lake, and the native runtime headers share this exact source.
# Apply after rules_lean's overlay so compiler selection is local to this repo.
final: prev:
let
  sources = builtins.fromJSON (builtins.readFile ./sources.json);
  source = sources.lean;
  leantarSource = sources.leantar;
  leantarPlatform = leantarSource.platforms.${prev.stdenv.hostPlatform.system}
    or (throw "Unsupported leantar platform: ${prev.stdenv.hostPlatform.system}");
  leantar = prev.runCommand "leantar-${leantarSource.version}" {
    src = prev.fetchzip {
      url = "https://github.com/digama0/leangz/releases/download/v${leantarSource.version}/leantar-v${leantarSource.version}-${leantarPlatform.target}.tar.gz";
      inherit (leantarPlatform) sha256;
    };
  } ''
    install -Dm755 "$src/leantar" "$out/bin/leantar"
  '';
in {
  lean4_upstream_std = prev.lean4_upstream_std.overrideAttrs (old: {
    inherit (source) version;
    src = prev.fetchFromGitHub {
      owner = "leanprover";
      repo = "lean4";
      inherit (source) rev sha256;
    };

    # The inherited postPatch embeds the previous compiler's revision.
    postPatch = ''
      substituteInPlace src/CMakeLists.txt \
        --replace-fail 'set(GIT_SHA1 "")' 'set(GIT_SHA1 "${source.rev}")'
      rm -rf src/lake/examples/git/
    '';

    # Keep the pinned C/C++ compiler, libuv, GMP, and CaDiCaL. Lean 4.35 uses
    # leantar 0.1.20; replace the old helper rather than leaving both on PATH.
    # CMake also needs git when declaring its optional independent checkers.
    nativeBuildInputs = builtins.filter
      (input: !(prev.lib.hasPrefix "leantar-" (input.name or "")))
      old.nativeBuildInputs ++ [ leantar prev.gitMinimal ];
    # Lean 4.35's native runtime links OpenSSL 3.
    buildInputs = old.buildInputs ++ [ prev.openssl ];
    cmakeFlags = builtins.filter
      (flag: !(prev.lib.hasPrefix "-DLEANTAR=" flag))
      old.cmakeFlags ++ [ "-DLEANTAR=${leantar}/bin/leantar" ];
    # The inherited version check expects the obsolete "v" output prefix.
    passthru = old.passthru // {
      tests = old.passthru.tests // {
        version = prev.testers.testVersion {
          package = final.lean4_upstream_std;
          version = source.version;
        };
      };
    };
  });
}
