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
    harness_flags+=(-Wl,--wrap=getrandom)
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
    harness_flags+=(-Wl,-export_dynamic)
fi

echo "Testing portable shims with $cc ${flags[*]}"
CC="$cc" bash "$root/scripts/build_lake_native.sh" "$work/native.a" "$runtime" \
    "$work/third_party" --portable "${flags[@]}"
"$cc" "${flags[@]}" "${harness_flags[@]}" -I "$runtime" "$root/Test/shim_sanitizer_test.c" \
    "$work/native.a" -o "$work/shim_sanitizer_test"

"$work/shim_sanitizer_test"
