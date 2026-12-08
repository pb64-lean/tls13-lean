# Build overlay for the @hacl http_archive (hacl-star dist/, gcc-compatible).
#
# Exposes the verified HACL* translation units required by tls13-lean:
#   SHA-256/384/512   Hacl_Hash_SHA2.c (+ Vale SHA-NI on Linux/macOS x86_64)
#   HMAC-SHA256/384   Hacl_HMAC.c (agile core; see hash family below)
#   HKDF-SHA256/384   Hacl_HKDF.c
#   X25519            Hacl_Curve25519_51.c (portable 51-bit limbs)
#   P-256 ECDH/ECDSA  Hacl_P256.c
#   Ed25519           Hacl_Ed25519.c
#   ChaCha20-Poly1305 Hacl_AEAD_Chacha20Poly1305.c + Hacl_Chacha20.c + Hacl_MAC_Poly1305.c
#   AES-128/256-GCM   Vale assembly on Linux/macOS x86_64
#   64-bit Bignum     Hacl_Bignum64.c + Hacl_Bignum.c (constant-time RSA & EC scalar arithmetic)
#
# Hacl_HMAC.c routes through an agile hash core that references every hash HACL
# supports, so its object drags in the full hash family at link time:
#   Hacl_Hash_Blake2b.c Hacl_Hash_Blake2s.c Hacl_Hash_MD5.c
#   Hacl_Hash_SHA1.c    Hacl_Hash_SHA3.c    Lib_Memzero0.c

package(default_visibility = ["//visibility:public"])

load("@rules_cc//cc:defs.bzl", "cc_library")

exports_files(["LICENSE.txt"])

config_setting(
    name = "linux_x86_64",
    constraint_values = ["@platforms//os:linux", "@platforms//cpu:x86_64"],
)

config_setting(
    name = "macos_x86_64",
    constraint_values = ["@platforms//os:macos", "@platforms//cpu:x86_64"],
)

config_setting(
    name = "force_scalar",
    define_values = {"tls13_force_scalar": "true"},
)

_INCLUDE_ROOTS = [
    "gcc-compatible",
    "karamel/include",
    "karamel/krmllib/dist/minimal",
]

cc_library(
    name = "hacl",
    srcs = [
        "gcc-compatible/Hacl_Hash_SHA2.c",
        "gcc-compatible/Hacl_HMAC.c",
        "gcc-compatible/Hacl_HKDF.c",
        "gcc-compatible/Hacl_Curve25519_51.c",
        "gcc-compatible/Hacl_Ed25519.c",
        "gcc-compatible/Hacl_P256.c",
        "gcc-compatible/Hacl_AEAD_Chacha20Poly1305.c",
        "gcc-compatible/Hacl_Chacha20.c",
        "gcc-compatible/Hacl_MAC_Poly1305.c",
        "gcc-compatible/Hacl_Bignum.c",
        "gcc-compatible/Hacl_Bignum64.c",
        # Hash family pulled in transitively by Hacl_HMAC's agile core.
        "gcc-compatible/Hacl_Hash_Blake2b.c",
        "gcc-compatible/Hacl_Hash_Blake2s.c",
        "gcc-compatible/Hacl_Hash_MD5.c",
        "gcc-compatible/Hacl_Hash_SHA1.c",
        "gcc-compatible/Hacl_Hash_SHA3.c",
        "gcc-compatible/Lib_Memzero0.c",
    ] + select({
        ":linux_x86_64": [
            "vale/sha256-x86_64-linux.S",
            "vale/aesgcm-x86_64-linux.S",
        ],
        ":macos_x86_64": [
            "vale/sha256-x86_64-darwin.S",
            "vale/aesgcm-x86_64-darwin.S",
        ],
        "//conditions:default": [],
    }),
    hdrs = glob([
        "gcc-compatible/*.h",
        "gcc-compatible/internal/*.h",
        "karamel/include/**/*.h",
        "karamel/krmllib/dist/minimal/*.h",
    ]),
    # karamel output leaves some helper parameters unused; these are not real
    # defects and would otherwise fail -Werror builds.
    copts = [
        "-Wno-unused-parameter",
        "-Wno-unused-but-set-variable",
    ],
    defines = select({
        ":linux_x86_64": ["TLS13_HACL_SHA_NI", "TLS13_HACL_VALE_AESGCM"],
        ":macos_x86_64": ["TLS13_HACL_SHA_NI", "TLS13_HACL_VALE_AESGCM"],
        "//conditions:default": [],
    }) + select({
        ":force_scalar": ["TLS13_HACL_FORCE_SCALAR"],
        "//conditions:default": [],
    }),
    includes = _INCLUDE_ROOTS,
)
