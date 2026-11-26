# Lean, Std, Lake, and the native runtime headers share this exact source.
# `lean4_upstream_std` is nixpkgs' Lean package rebuilt from the pinned
# upstream revision, so compiler selection is local to this repository.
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
  lean4_upstream_std = prev.lean4.overrideAttrs (old: {
    inherit (source) version;
    src = prev.fetchFromGitHub {
      owner = "leanprover";
      repo = "lean4";
      inherit (source) rev sha256;
    };

    # nixpkgs' postPatch embeds its own compiler's revision.
    postPatch = ''
      substituteInPlace src/CMakeLists.txt \
        --replace-fail 'set(GIT_SHA1 "")' 'set(GIT_SHA1 "${source.rev}")'
      rm -rf src/lake/examples/git/
    '';

    # Lean 4.35 packs its outputs with leantar 0.1.20, and CMake needs git
    # when declaring its optional independent checkers.
    nativeBuildInputs =
      old.nativeBuildInputs
      ++ [ prev.pkg-config ]
      ++ prev.lib.optionals prev.stdenv.isDarwin [ prev.darwin.cctools ]
      ++ [ leantar prev.gitMinimal ];
    # Std's async runtime uses libuv, the bundled SAT checker uses CaDiCaL,
    # and Lean 4.35's native runtime links OpenSSL 3.
    buildInputs = old.buildInputs ++ [ prev.libuv prev.cadical prev.openssl ];
    cmakeFlags = old.cmakeFlags ++ [
      "-DUSE_MIMALLOC=OFF"
      "-DLEANTAR=${leantar}/bin/leantar"
    ];
    # nixpkgs' version check expects the obsolete "v" output prefix.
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
