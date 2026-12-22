#!/usr/bin/env bash
# Lake tracks the inputs. Each invocation builds a fresh archive so that no
# objects or patched sources can leak across changes of target or backend.
set -euo pipefail

usage() {
    echo "Usage: $0 <output> <lean-include> <third-party> (--tcp-fd435 | --tcp-close | --tcp-none) [--portable <flags...>]" >&2
    exit 2
}

case ${4:-} in
    --tcp-fd435) tcp_define=-DTLS13_TCP_REQUIRE_435=1 ;;
    --tcp-close) tcp_define=-DTLS13_HAVE_LEAN_UV_TCP_CLOSE=1 ;;
    --tcp-none)  tcp_define=-DTLS13_HAVE_LEAN_UV_TCP_CLOSE=0 ;;
    *) usage ;;
esac
output=$1
lean_include=$2
third_party=$3
shift 4
# The sanitizer runner uses the same pins, translation units and include paths.
# Its portable build excludes assembly, which C sanitizers cannot instrument.
cflags=(-O2 -fPIC)
portable=0
if (( $# )); then
    [[ $1 == --portable ]] || usage
    shift
    cflags=(-fPIC "$@")
    portable=1
fi
root=$(cd "$(dirname "$0")/.." && pwd)
archives="$third_party/archives"
cache=${TLS13_LAKE_ARCHIVE_CACHE:-$archives}

cc=${CC:-cc}
if [[ -z ${CC:-} ]] && ! command -v cc >/dev/null; then
    cc=$(command -v gcc || command -v clang)
fi
ar=${AR:-ar}

case "$(uname -s)" in
    Linux)  os=linux ;;
    Darwin) os=darwin ;;
    *) echo "tls13-lean requires Linux or macOS" >&2; exit 1 ;;
esac
arch=$(uname -m)
case "$arch" in
    x86_64|arm64|aarch64) ;;
    *) echo "Unsupported tls13-lean architecture: $arch" >&2; exit 1 ;;
esac

mkdir -p "$(dirname "$output")" "$third_party"
work=$(mktemp -d "$third_party/build.XXXXXXXX")
trap 'rm -rf "$work"' EXIT

# Prefer the configured cache. Accept both <repository>-<commit>.tar.gz
# and the URL basename. Hash and extract the same private copy.
unpack() {
    local dest=$1 url=$2 prefix=$3 expected=$4
    local name="${prefix%%/*}.tar.gz" file="$work/$dest.tar.gz"
    local archive="$cache/$name" path actual tmp
    for path in "$cache/$name" "$cache/${url##*/}" "$archives/$name" "$archives/${url##*/}"; do
        if [[ -f $path ]]; then
            archive=$path
            break
        fi
    done
    if [[ -f $archive ]]; then
        cp "$archive" "$file"
    else
        curl -fsSL "$url" -o "$file"
    fi
    if command -v sha256sum >/dev/null; then
        actual=$(sha256sum < "$file")
    else
        actual=$(shasum -a 256 < "$file")
    fi
    if [[ ${actual%% *} != "$expected" ]]; then
        echo "SHA-256 mismatch for $archive: expected $expected, got ${actual%% *}" >&2
        exit 1
    fi
    tar -xzf "$file" -C "$work" "$prefix"
    mv "$work/$prefix" "$work/$dest"
    if [[ ! -e $archive ]]; then
        mkdir -p "$cache"
        # Publish by atomic rename even when $work and $cache are on different filesystems.
        tmp=$(mktemp "$cache/.${name}.XXXXXXXX")
        if ! cp "$file" "$tmp" || ! mv -f "$tmp" "$archive"; then
            rm -f "$tmp"
            return 1
        fi
    fi
}

# Keep these URL, strip_prefix and SHA-256 triples in sync with MODULE.bazel.
unpack hacl \
    https://github.com/hacl-star/hacl-star/archive/504c2987452f87fe44bce9b9f12e19d6e051761f.tar.gz \
    hacl-star-504c2987452f87fe44bce9b9f12e19d6e051761f/dist \
    e32f7add802f44e12c3f347824ddfd074abfe5cd5ccb291a942786a8c36af52c
patch -s -p1 -d "$work/hacl" < "$root/third_party/hacl/sha_ni.patch"
unpack bearssl \
    https://bearssl.org/bearssl-0.6.tar.gz \
    bearssl-0.6 \
    6705bba1714961b41a728dfc5debbe348d2966c117649392f8c8139efc83ff14
unpack fiat_crypto \
    https://github.com/mit-plv/fiat-crypto/archive/5899c99a657329d6453530345e23d5898f96dcf4.tar.gz \
    fiat-crypto-5899c99a657329d6453530345e23d5898f96dcf4 \
    58d17a4f6ccca725b2b0808e80e04b8ac231d017e10a923279ebe683be6f5d4e
unpack mlkem_native \
    https://github.com/pq-code-package/mlkem-native/archive/d1b2fe782888bdb761a50336012923180be7f502.tar.gz \
    mlkem-native-d1b2fe782888bdb761a50336012923180be7f502 \
    7c7a10464ba3c62d5657a70da495539ab7f28e464cff80eb9d8173e2bc91c4d3

compile() {
    local source=$1 base=${1##*/}
    shift
    "$cc" "${cflags[@]}" "$@" -c "$source" -o "$work/${base%.*}.o"
}

# Mirror third_party/*/*.BUILD. The deps' include paths and defines also
# propagate to the Lean FFI shims, just as they do under rules_cc.
hacl=(
    -I "$work/hacl/gcc-compatible"
    -I "$work/hacl/karamel/include"
    -I "$work/hacl/karamel/krmllib/dist/minimal"
)
if [[ ${TLS13_FORCE_SCALAR:-0} == 1 ]]; then
    hacl+=(-DTLS13_HACL_FORCE_SCALAR)
fi
if [[ $arch == x86_64 && $portable == 0 ]]; then
    hacl+=(-DTLS13_HACL_SHA_NI -DTLS13_HACL_VALE_AESGCM)
    compile "$work/hacl/vale/sha256-x86_64-$os.S" "${hacl[@]}"
    compile "$work/hacl/vale/aesgcm-x86_64-$os.S" "${hacl[@]}"
fi
for unit in Hacl_Hash_SHA2 Hacl_HMAC Hacl_HKDF Hacl_Curve25519_51 Hacl_Ed25519 \
    Hacl_P256 Hacl_AEAD_Chacha20Poly1305 Hacl_Chacha20 Hacl_MAC_Poly1305 \
    Hacl_Bignum Hacl_Bignum64 Hacl_Hash_Blake2b Hacl_Hash_Blake2s \
    Hacl_Hash_MD5 Hacl_Hash_SHA1 Hacl_Hash_SHA3 Lib_Memzero0; do
    # -std=gnu11 keeps ATOMIC_VAR_INIT in sha_ni.patch available when GCC 15+
    # or Clang defaults to C23. -fmacro-prefix-map keeps temporary paths out of __FILE__.
    compile "$work/hacl/gcc-compatible/$unit.c" "${hacl[@]}" -std=gnu11 -fmacro-prefix-map="$work/"= \
        -Wno-unused-parameter -Wno-unused-but-set-variable
done

bearssl=(-I "$work/bearssl/inc" -I "$work/bearssl/src")
for unit in aead/gcm codec/dec32le codec/enc32le hash/ghash_ctmul64 \
    symcipher/aes_ct64 symcipher/aes_ct64_ctr symcipher/aes_ct64_enc; do
    compile "$work/bearssl/src/$unit.c" "${bearssl[@]}"
done

mlkem=(
    -I "$work/mlkem_native/mlkem"
    -DMLK_CONFIG_PARAMETER_SET=768
    -DMLK_CONFIG_NAMESPACE_PREFIX=tls13_mlkem768
    -DMLK_CONFIG_NO_RANDOMIZED_API
)
compile "$work/mlkem_native/mlkem/mlkem_native.c" "${mlkem[@]}" -std=c90 -Wall -Wextra

# Match the C sources in HaclStar/BUILD.bazel. Lake also traces their three headers.
shim_flags=(-std=gnu11 -Wall -Wextra -Werror -I "$lean_include")
for source in aes_gcm_shim.c hacl_shim.c mlkem_shim.c nist_ec_shim.c \
    pbkdf2_shim.c random_shim.c rsa_shim.c signature_shim.c; do
    compile "$root/HaclStar/shim/$source" "${shim_flags[@]}" \
        "${bearssl[@]}" -I "$work/fiat_crypto/fiat-c/src" "${hacl[@]}" "${mlkem[@]}"
done
compile "$root/HaclStar/shim/tcp_shim.c" "${shim_flags[@]}" "$tcp_define"

"$ar" rcs "$work/libtls13_native.a" "$work"/*.o
mv "$work/libtls13_native.a" "$output"
