#!/usr/bin/env bash
# Drive the one-shot Lean TLS server with OpenSSL, curl, optional Go, and the
# Lean client. Run under Bazel or from a checkout with Lake-built binaries.
set -euo pipefail

if [[ -n ${TEST_SRCDIR:-} ]]; then
  cd "${TEST_SRCDIR}/${TEST_WORKSPACE:-_main}"
else
  cd "$(dirname "$0")/../.."
fi

harness() {
  local role=$1
  if [[ -n ${TEST_SRCDIR:-} ]]; then
    echo "Test/tls_external_${role}"
  elif [[ -x .lake/build/bin/tls13-external-${role} ]]; then
    echo ".lake/build/bin/tls13-external-${role}"
  else
    echo "bazel-bin/Test/tls_external_${role}"
  fi
}

SERVER_BIN=${TLS_SERVER_BIN:-$(harness server)}
CLIENT_BIN=${TLS_CLIENT_BIN:-$(harness client)}
echo "[interop] server=$SERVER_BIN client=$CLIENT_BIN"
CERT=Test/Fixtures/Tls/server_cert.pem
IDENTITY=Test/Fixtures/Identity
for tool in "$SERVER_BIN" "$CLIENT_BIN" openssl curl timeout awk; do
  command -v "$tool" >/dev/null || { echo "missing executable: $tool" >&2; exit 1; }
done

WORK=$(mktemp -d "${TEST_TMPDIR:-${TMPDIR:-/tmp}}/tls-server.XXXXXXXX")
PORT=${TLS_INTEROP_PORT:-$((20000 + RANDOM % 40000))}
SERVER_PID=""
SERVER_LOG="$WORK/server.log"
CLIENT_LOG="$WORK/client.log"
unset TLS13_TEST_SUITES TLS13_TEST_CLIENT_CA TLS13_TEST_RETRY_COOKIE

cleanup() {
  local rc=$?
  if [[ -n $SERVER_PID ]]; then
    kill "$SERVER_PID" 2>/dev/null || true
    wait "$SERVER_PID" 2>/dev/null || true
  fi
  if (( rc )); then
    echo '--- server log ---' >&2
    cat "$SERVER_LOG" >&2 || true
    echo '--- client log ---' >&2
    cat "$CLIENT_LOG" >&2 || true
  fi
  rm -rf "$WORK"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

# A TCP readiness probe would consume this server's only connection.
start_server() {
  local readsize=$1 attempt i
  for ((attempt=0; attempt<5; ++attempt)); do
    PORT=$((PORT + 1))
    : >"$SERVER_LOG"
    timeout 30 "$SERVER_BIN" "$PORT" "$readsize" >"$SERVER_LOG" 2>&1 &
    SERVER_PID=$!
    for ((i=0; i<100; ++i)); do
      if grep -Fqx "READY 127.0.0.1:$PORT" "$SERVER_LOG"; then return 0; fi
      if ! kill -0 "$SERVER_PID" 2>/dev/null; then break; fi
      sleep 0.05
    done
    # Retry a busy loopback port only. Propagate all other startup failures.
    if ! grep -Eiq 'address already in use|EADDRINUSE' "$SERVER_LOG"; then
      echo "server failed to start" >&2
      return 1
    fi
    wait "$SERVER_PID" || true
    SERVER_PID=""
  done
  echo "no free loopback port" >&2
  return 1
}

# Check both exit statuses, including late failures after NEGOTIATED.
run_case() {
  local name=$1 mode=$2 readsize=$3 client_rc=0 server_rc=0
  shift 3
  echo "[interop] $name"
  : >"$CLIENT_LOG"
  start_server "$readsize"
  "$@" >"$CLIENT_LOG" 2>&1 || client_rc=$?
  wait "$SERVER_PID" || server_rc=$?
  SERVER_PID=""
  if (( client_rc || server_rc )); then
    echo "$name failed (client=$client_rc server=$server_rc)" >&2
    return 1
  fi
  grep '^NEGOTIATED ' "$SERVER_LOG"
  if [[ $mode == http ]]; then
    grep -E '^APP_RECV_BYTES [1-9][0-9]*$' "$SERVER_LOG"
  else
    grep -qx 'APP_RECV_BYTES 0' "$SERVER_LOG"
  fi
}

openssl_client() {
  timeout 20 openssl s_client -connect "127.0.0.1:$PORT" -tls1_3 -brief \
    -CAfile "$CERT" -servername localhost -verify_hostname localhost -verify_return_error "$@"
}

# Handshake-only clients send close_notify immediately after Finished.
run_case openssl-default handshake 16384 openssl_client </dev/null
grep -q 'TLS_CHACHA20_POLY1305_SHA256' "$CLIENT_LOG"
run_case openssl-hrr handshake 16384 openssl_client -groups P-384:X25519 </dev/null
grep -qx 'HRR cookie=false share=true' "$SERVER_LOG"

openssl_http() {
  printf 'GET / HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n' |
    openssl_client -ign_eof -alpn http/1.1 >"$WORK/response"
}

# Restrict only the server. OpenSSL must report the forced suite and get the body.
check_suite() {
  TLS13_TEST_SUITES=$1 run_case "openssl-$1" http 16384 openssl_http
  grep -Fq "$2" "$CLIENT_LOG"
  grep -q '^HTTP/1.1 200 OK' "$WORK/response"
  grep -qx 'OK' "$WORK/response"
}
check_suite aes128 TLS_AES_128_GCM_SHA256
check_suite aes256 TLS_AES_256_GCM_SHA384
check_suite chacha20 TLS_CHACHA20_POLY1305_SHA256

curl_client() {
  timeout 20 curl --noproxy '*' --http1.1 -sS --fail --cacert "$CERT" \
    --connect-to "localhost:$PORT:127.0.0.1:$PORT" "https://localhost:$PORT/"
}
run_case curl-default http 16384 curl_client
[[ $(cat "$CLIENT_LOG") == OK ]]
run_case curl-fragmented http 7 curl_client
[[ $(cat "$CLIENT_LOG") == OK ]]

# The forced retry client uses the X25519MLKEM768 constant from Go 1.24.
run_go_cases() {
  if ! command -v go >/dev/null; then
    echo '[interop] SKIP go crypto/tls cases: go not on PATH'
    return 0
  fi
  export GOTOOLCHAIN=local GOPROXY=off
  local version pattern='^(devel )?go([1-9][0-9]*)\.(0|[1-9][0-9]*)(\.[0-9]+|(beta|rc)[0-9]+)?(-.+)?$'
  version=$(go env GOVERSION) || { echo 'go env GOVERSION failed' >&2; exit 1; }
  if [[ ! $version =~ $pattern ]]; then
    echo "unexpected go env GOVERSION output: $version" >&2
    exit 1
  fi
  if (( BASH_REMATCH[2] == 1 && BASH_REMATCH[3] < 24 )); then
    echo "[interop] SKIP go crypto/tls cases: $version is older than Go 1.24"
    return 0
  fi

  # Compile once, outside the one-shot server's timeout.
  export GOCACHE="$WORK/gocache" GOPATH="$WORK/gopath" GOFLAGS=""
  timeout 120 go build -o "$WORK/goclient" Test/interop/goclient/main.go
  go_client() {
    timeout 20 "$WORK/goclient" -addr "127.0.0.1:$PORT" -cafile "$CERT" "$@"
  }
  run_case go-default http 16384 go_client
  grep -qx 'GO-OK' "$CLIENT_LOG"
  run_case go-hrr http 16384 go_client -hrr
  grep -qx 'GO-OK' "$CLIENT_LOG"
  grep -qx 'HRR cookie=false share=true' "$SERVER_LOG"
}
run_go_cases

TLS13_TEST_CLIENT_CA="$IDENTITY/root.pem" run_case openssl-mtls handshake 16384 \
  openssl_client -cert "$IDENTITY/client.pem" -key "$IDENTITY/client-key.pem" \
    -cert_chain "$IDENTITY/root.pem" </dev/null
grep -qx 'CLIENT_CERTIFICATES 2' "$SERVER_LOG"

# Exercise independent CertificateVerify implementations with leaf-only
# presentations. The configured root must complete each verified path.
openssl_mtls() {
  local number=$1 key=$2 scheme=$3
  awk -v n="$number" '/BEGIN CERTIFICATE/ { ++i } i == n' \
    Test/Fixtures/PKIX/clients.pem >"$WORK/leaf.pem"
  TLS13_TEST_CLIENT_CA="$IDENTITY/root.pem" run_case "openssl-mtls-$scheme" handshake 7 \
    openssl_client -cert "$WORK/leaf.pem" -key "Test/Fixtures/$key" \
    -sigalgs "ed25519:$scheme" </dev/null
  grep -qx 'CLIENT_CERTIFICATES 1' "$SERVER_LOG"
}
openssl_mtls 1 ECDSA/p256-vector-sec1.key ecdsa_secp256r1_sha256
openssl_mtls 2 ECDSA/p384-sec1.key ecdsa_secp384r1_sha384
openssl_mtls 3 ECDSA/p521-sec1.key ecdsa_secp521r1_sha512
for hash in sha256 sha384 sha512; do
  openssl_mtls 4 RSA/rsa2048-pkcs1.key "rsa_pss_rsae_$hash"
done

lean_client() {
  timeout 20 "$CLIENT_BIN" --port "$PORT" --cafile "$CERT" \
    --http-get / --expect $'\r\n\r\nOK' --alpn http/1.1 "$@"
}
check_loopback() {
  grep -q "^CONNECTED .*alpn=http/1.1 hrr=$1" "$CLIENT_LOG"
  grep -E '^APP_RECV_BYTES [1-9][0-9]*$' "$CLIENT_LOG"
  grep -qx 'CLOSED_OK' "$CLIENT_LOG"
}

run_case lean-default http 16384 lean_client
check_loopback false

# Advertise groups but defer every share until the retry.
run_case lean-empty-shares http 16384 lean_client \
  --suites aes256 --groups x25519,p256 --initial-shares none
check_loopback true
grep -qx 'HRR cookie=false share=true' "$SERVER_LOG"

# An X25519 share is already present, so only the cookie can force this retry.
TLS13_TEST_RETRY_COOKIE=loopback-cookie run_case lean-cookie-hrr http 7 lean_client --read-size 7
check_loopback true
grep -qx 'HRR cookie=true share=false' "$SERVER_LOG"

TLS13_TEST_CLIENT_CA="$IDENTITY/root.pem" run_case lean-mtls http 16384 lean_client \
  --client-cert "$IDENTITY/client.pem" --client-key "$IDENTITY/client-key.pem"
check_loopback false
grep -qx 'CLIENT_CERTIFICATES 1' "$SERVER_LOG"
echo '[interop] all cases passed'
