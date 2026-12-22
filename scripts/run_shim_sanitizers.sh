#!/usr/bin/env bash
# Instrument every portable native dependency as well as the Lean FFI boundary.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/tls13-sanitizers.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
runtime="$root/Test/shim_runtime"
export TLS13_LAKE_ARCHIVE_CACHE=${TLS13_LAKE_ARCHIVE_CACHE:-"$root/.lake/build/third_party/archives"}

# Honor CC, including wrappers and macOS cc (Apple Clang).
cc=${CC:-$(command -v clang || command -v gcc || command -v cc)}
macros=$("$cc" -dM -E -x c /dev/null)
flags=("-fsanitize=address,undefined" -fno-sanitize-recover=all
       -fno-omit-frame-pointer -O1 -g -Wall -Wextra -Werror)
harness_flags=(-std=gnu11)
if [[ $macros == *"__clang__"* ]]; then
    flags+=(-fsanitize=function)
elif [[ $macros != *"__GNUC__"* ]]; then
    echo "Set CC to Clang or GCC with sanitizer support" >&2
    exit 1
fi

export ASAN_OPTIONS="${ASAN_OPTIONS:+$ASAN_OPTIONS:}halt_on_error=1"
export UBSAN_OPTIONS="${UBSAN_OPTIONS:+$UBSAN_OPTIONS:}halt_on_error=1:print_stacktrace=1"
if [[ $(uname -s) == Linux ]]; then
    flags+=(-pthread)
    harness_flags+=("-Wl,--wrap=getrandom")
    detect_leaks=1
    # LSan needs ptrace to stop all threads. Probe an empty program only for
    # local builds. CI always requires LSan, and harness failures are final.
    if [[ -z ${CI:-} ]]; then
        printf '%s\n' 'int main(void) { return 0; }' |
            "$cc" "${flags[@]}" -x c - -o "$work/lsan_probe"
        if ! ASAN_OPTIONS="$ASAN_OPTIONS:detect_leaks=1" "$work/lsan_probe" 2>"$work/lsan.log"; then
            if ! grep -q 'LeakSanitizer does not work under ptrace' "$work/lsan.log"; then
                cat "$work/lsan.log" >&2
                exit 1
            fi
            echo "LSan cannot inspect threads here. Checking ASan heap balance after every case." >&2
            flags+=(-DTLS13_CHECK_ASAN_HEAP)
            detect_leaks=0
        fi
    fi
    export ASAN_OPTIONS="$ASAN_OPTIONS:detect_leaks=$detect_leaks"
elif [[ $(uname -s) == Darwin ]]; then
    # Let the shim find the harness's uv_fileno stub via dlsym.
    harness_flags+=("-Wl,-export_dynamic")
fi

echo "Testing portable shims with $cc ${flags[*]}"
tcp="$root/HaclStar/shim/tcp_shim.c"
reject_descriptor() {
    local version=$1
    shift
    if "$cc" -std=gnu11 -fsyntax-only -I "$runtime" \
        -DTLS13_TCP_REQUIRE_435=1 "$@" "$tcp" >"$work/guard.log" 2>&1; then
        echo "Descriptor backend unexpectedly compiled on Lean $version" >&2
        exit 1
    fi
    if ! grep -Fq 'The descriptor backend requires stable Lean 4.35.0' "$work/guard.log"; then
        cat "$work/guard.log" >&2
        exit 1
    fi
}
reject_descriptor 4.36.0 -DLEAN_VERSION_MINOR=36
reject_descriptor 4.35.1 -DLEAN_VERSION_PATCH=1
reject_descriptor 4.35.0-dev -DLEAN_VERSION_IS_RELEASE=0
# Isolate the description guard even if the release flag is set.
reject_descriptor 4.35.0-rc1 '-DLEAN_SPECIAL_VERSION_DESC="rc1"'

CC="$cc" bash "$root/scripts/build_lake_native.sh" "$work/native.a" "$runtime" \
    "$work/third_party" --tcp-fd435 --portable "${flags[@]}"

# Reuse the instrumented crypto objects without letting the original TCP
# object satisfy any missing symbols in the other configurations.
cp "$work/native.a" "$work/crypto.a"
"${AR:-ar}" ds "$work/crypto.a" tcp_shim.o

run_harness() {
    local expected=$1 version=$2
    shift 2
    echo "Testing $expected on Lean $version headers"
    "$cc" "${flags[@]}" "${harness_flags[@]}" -I "$runtime" -DTLS13_TEST_TCP_MODE="$expected" \
        "$root/Test/shim_sanitizer_test.c" "$@" -o "$work/shim_sanitizer_test"
    "$work/shim_sanitizer_test"
}

test_tcp() {
    local expected=$1 version=$2
    shift 2
    "$cc" "${flags[@]}" -std=gnu11 -fPIC -I "$runtime" "$@" -c "$tcp" -o "$work/tcp_shim.o"
    run_harness "$expected" "$version" "$work/tcp_shim.o" "$work/crypto.a"
}

test_tcp TCP_CLOSE 4.37.0-rc1 -DTLS13_HAVE_LEAN_UV_TCP_CLOSE=1 -DLEAN_VERSION_MINOR=37 \
    -DLEAN_VERSION_IS_RELEASE=0 '-DLEAN_SPECIAL_VERSION_DESC="rc1"'
test_tcp TCP_CLOSE 4.37.1 -DTLS13_HAVE_LEAN_UV_TCP_CLOSE=1 -DLEAN_VERSION_MINOR=37 -DLEAN_VERSION_PATCH=1
test_tcp TCP_CLOSE 4.38.0-rc2 -DTLS13_HAVE_LEAN_UV_TCP_CLOSE=1 -DLEAN_VERSION_MINOR=38 \
    -DLEAN_VERSION_IS_RELEASE=0 '-DLEAN_SPECIAL_VERSION_DESC="rc2"'

test_tcp TCP_NONE 4.36.0 -DTLS13_HAVE_LEAN_UV_TCP_CLOSE=1 -DLEAN_VERSION_MINOR=36
test_tcp TCP_NONE 4.37.0-dev -DTLS13_HAVE_LEAN_UV_TCP_CLOSE=0 -DLEAN_VERSION_MINOR=37 \
    -DLEAN_VERSION_IS_RELEASE=0
test_tcp TCP_NONE 5.0.0 -DTLS13_HAVE_LEAN_UV_TCP_CLOSE=1 -DLEAN_VERSION_MAJOR=5 -DLEAN_VERSION_MINOR=0

run_harness TCP_FD435 4.35.0 "$work/native.a"
