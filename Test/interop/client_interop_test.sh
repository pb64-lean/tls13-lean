#!/usr/bin/env bash
# Client interoperability gate: the tls13-lean client against OpenSSL s_server.
#
# Drives the one-shot client harness (Test:tls_external_client) against
# `openssl s_server -tls1_3` and checks, for every case, that the handshake
# completes, that the server receives the client's line and the client the
# server's reply, and that the client's RFC 8446 exporter equals OpenSSL's
# SSL_export_keying_material (-keymatexport):
#
#   1. each cipher suite (the server allows only that one) with each group
#      (the server allows only X25519, P-256, P-384 or P-521);
#   2. each server certificate key: ECDSA P-256, P-384 and P-521, RSA
#      (rsa_pss_rsae_sha256) and Ed25519;
#   3. the client offering a single suite (--suite) against a server that
#      allows all three;
#   4. KeyUpdate under TLS_AES_256_GCM_SHA384: the server sends one ("k") or
#      requests one ("K") before its reply;
#   5. client authentication under each suite: -Verify 1 makes the server
#      demand a certificate, and it checks the client's Ed25519
#      CertificateVerify and Finished (Test/Fixtures/Identity).
#
# openssl is required on PATH. Run it from the repository root, with the
# client binary as the first argument or in CLIENT_BIN (default: the Lake
# build's), or under Bazel:
#
#   bazel test //Test:client_interop_test --test_output=streamed
#   lake build tls_external_client && Test/interop/client_interop_test.sh
#
# It binds loopback TCP ports and shells out to openssl, so the Bazel target
# is tagged manual/local and excluded from the hermetic //... wildcard. Set
# TLS_INTEROP_PORT to pin the first port (each case increments from there).

set -u

FAILURES=0
CASES=0
SERVER_PID=""

note() { echo "[client-interop] $*"; }

fail() {
  echo "[client-interop] FAIL: $*" >&2
  FAILURES=$((FAILURES + 1))
}

cleanup() {
  if [[ -n "${SERVER_PID}" ]] && kill -0 "${SERVER_PID}" 2>/dev/null; then
    kill "${SERVER_PID}" 2>/dev/null || true
    wait "${SERVER_PID}" 2>/dev/null || true
  fi
}
trap cleanup EXIT

# --- Locate inputs (bazel runfiles first, then a repo-root invocation). ---
runfile() {
  local rel="$1"
  if [[ -n "${TEST_SRCDIR:-}" && -e "${TEST_SRCDIR}/_main/${rel}" ]]; then
    echo "${TEST_SRCDIR}/_main/${rel}"
  elif [[ -e "${rel}" ]]; then
    echo "${rel}"
  else
    echo ""
  fi
}

CLIENT_BIN="${1:-${CLIENT_BIN:-}}"
if [[ -z "${CLIENT_BIN}" ]]; then
  CLIENT_BIN="$(runfile Test/tls_external_client)"
  [[ -n "${CLIENT_BIN}" ]] || CLIENT_BIN="$(runfile .lake/build/bin/tls_external_client)"
fi
IDENTITY="$(runfile Test/Fixtures/Identity/root.pem)"
[[ -n "${CLIENT_BIN}" && -x "${CLIENT_BIN}" ]] || { echo "client harness not found" >&2; exit 1; }
[[ -f "${IDENTITY}" ]] || { echo "identity fixtures not found" >&2; exit 1; }
command -v openssl >/dev/null || { echo "openssl not on PATH" >&2; exit 1; }
note "$(openssl version)"

# The harness reads Test/Fixtures/Identity relative to its working directory,
# so run it from the directory that contains that relative path.
CLIENT_BIN="$(cd "$(dirname "${CLIENT_BIN}")" && pwd)/$(basename "${CLIENT_BIN}")"
ID_DIR="$(cd "$(dirname "${IDENTITY}")" && pwd)"
CLIENT_CWD="$(cd "${ID_DIR}/../../.." && pwd)"

WORK="${TEST_TMPDIR:-$(mktemp -d)}"
mkdir -p "${WORK}"
PORT="${TLS_INTEROP_PORT:-$(( 20000 + RANDOM % 40000 ))}"
LABEL="EXPORTER-tls13-lean-test"

# Server certificates, one per key type; all self-signed for localhost.
make_cert() {
  local name="$1"; shift
  openssl req -x509 "$@" -nodes -subj /CN=localhost -days 1 \
    -keyout "${WORK}/${name}-key.pem" -out "${WORK}/${name}.pem" 2>/dev/null \
    || { echo "cannot create the ${name} certificate" >&2; exit 1; }
}
make_cert p256 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -sha256
make_cert p384 -newkey ec -pkeyopt ec_paramgen_curve:P-384 -sha384
make_cert p521 -newkey ec -pkeyopt ec_paramgen_curve:P-521 -sha512
make_cert rsa -newkey rsa:2048 -sha256
make_cert ed25519 -newkey ed25519

# run_case NAME SERVER_INPUT "CLIENT OPTIONS" EXPECTED_SUITE SERVER_OPTIONS...
#
# SERVER_INPUT is a list of lines s_server reads from stdin, one per second
# after the handshake has had time to finish; the last one is the reply.
run_case() {
  local name="$1" input="$2" client_opts="$3" suite="$4"; shift 4
  local server_log="${WORK}/${name}.server.log" client_log="${WORK}/${name}.client.log"
  CASES=$((CASES + 1))
  PORT=$((PORT + 1))
  {
    sleep 2
    local line
    while IFS= read -r line; do echo "${line}"; sleep 1; done <<< "${input}"
    sleep 3
  } | openssl s_server -accept "${PORT}" -tls1_3 -naccept 1 \
      -keymatexport "${LABEL}" -keymatexportlen 32 "$@" >"${server_log}" 2>&1 &
  SERVER_PID=$!
  local i
  for i in $(seq 1 50); do
    grep -q "^ACCEPT" "${server_log}" 2>/dev/null && break
    sleep 0.1
  done
  # shellcheck disable=SC2086 # client_opts holds separate options
  (cd "${CLIENT_CWD}" && timeout 30 "${CLIENT_BIN}" "${PORT}" ${client_opts}) \
    >"${client_log}" 2>&1
  local rc=$?
  for i in $(seq 1 50); do
    kill -0 "${SERVER_PID}" 2>/dev/null || break
    sleep 0.1
  done
  kill "${SERVER_PID}" 2>/dev/null || true
  wait "${SERVER_PID}" 2>/dev/null || true
  SERVER_PID=""

  local expected reply
  expected="$(sed -n 's/.*Keying material: *//p' "${server_log}" | tr 'A-F' 'a-f')"
  reply="$(tail -n 1 <<< "${input}")"
  local problem=""
  if [[ ${rc} -ne 0 ]]; then
    problem="client exited with ${rc}"
  elif ! grep -qx "CONNECTED suite=${suite}" "${client_log}"; then
    problem="expected suite ${suite}"
  elif ! grep -q "hello from tls13-lean" "${server_log}"; then
    problem="server did not receive the client's line"
  elif ! grep -qx "REPLY ${reply}" "${client_log}"; then
    problem="client did not receive the server's reply"
  elif [[ ${#expected} -ne 64 ]] || ! grep -qx "EXPORTER ${expected}" "${client_log}"; then
    problem="exporter differs from OpenSSL's (${expected:-none})"
  fi
  if [[ -n "${problem}" ]]; then
    echo "--- ${name}: server log ---" >&2; cat "${server_log}" >&2 || true
    echo "--- ${name}: client log ---" >&2; cat "${client_log}" >&2 || true
    fail "${name}: ${problem}"
    return 1
  fi
  note "PASS ${name}"
  return 0
}

declare -A SUITE_CODE=(
  [TLS_AES_128_GCM_SHA256]=4865
  [TLS_AES_256_GCM_SHA384]=4866
  [TLS_CHACHA20_POLY1305_SHA256]=4867
)
P256=(-cert "${WORK}/p256.pem" -key "${WORK}/p256-key.pem")

# 1. Every suite with every group.
for suite in TLS_AES_128_GCM_SHA256 TLS_AES_256_GCM_SHA384 TLS_CHACHA20_POLY1305_SHA256; do
  for group in X25519 P-256 P-384 P-521; do
    run_case "${suite}-${group}" "pong from openssl" "" "${SUITE_CODE[${suite}]}" \
      -ciphersuites "${suite}" -groups "${group}" "${P256[@]}"
  done
done

# 2. Every server certificate key type (and so CertificateVerify scheme).
for key in p256 p384 p521 rsa ed25519; do
  run_case "certificate-${key}" "pong from openssl" "" 4866 \
    -ciphersuites TLS_AES_256_GCM_SHA384 -cert "${WORK}/${key}.pem" -key "${WORK}/${key}-key.pem"
done

# 3. The client's own suite choice, against a server that allows all three.
for choice in aes128:4865 aes256:4866 chacha20:4867; do
  run_case "client-suite-${choice%%:*}" "pong from openssl" "--suite ${choice%%:*}" \
    "${choice##*:}" "${P256[@]}"
done

# 4. KeyUpdate (48-byte secrets): s_server sends one, or requests one, and the
# client must decrypt the reply under the updated keys.
for update in k K; do
  run_case "key-update-${update}" "${update}
pong from openssl" "" 4866 -ciphersuites TLS_AES_256_GCM_SHA384 -msg "${P256[@]}" \
    && if ! grep -q ">>> TLS 1.3, Handshake \[length 0005\], KeyUpdate" \
        "${WORK}/key-update-${update}.server.log"; then
      fail "key-update-${update}: the server sent no KeyUpdate"
    elif [[ "${update}" = K ]] && ! grep -q "<<< TLS 1.3, Handshake \[length 0005\], KeyUpdate" \
        "${WORK}/key-update-${update}.server.log"; then
      fail "key-update-K: the client did not answer the requested KeyUpdate"
    fi
done

# 5. Client authentication: the server demands and verifies the client chain.
for suite in TLS_AES_128_GCM_SHA256 TLS_AES_256_GCM_SHA384 TLS_CHACHA20_POLY1305_SHA256; do
  run_case "mtls-${suite}" "pong from openssl" "--mtls" "${SUITE_CODE[${suite}]}" \
    -ciphersuites "${suite}" -cert "${ID_DIR}/server.pem" -key "${ID_DIR}/server-key.pem" \
    -CAfile "${ID_DIR}/root.pem" -Verify 1 -verify_return_error \
    && if ! grep -q "depth=0 CN *= *client" "${WORK}/mtls-${suite}.server.log"; then
      fail "mtls-${suite}: the server did not verify a client certificate"
    fi
done

if [[ ${FAILURES} -ne 0 ]]; then
  echo "[client-interop] ${FAILURES} of ${CASES} case(s) failed" >&2
  exit 1
fi
note "all ${CASES} cases passed"
