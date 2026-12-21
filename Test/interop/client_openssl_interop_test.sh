#!/usr/bin/env bash
# Live Tls.Client gate. Run via //Test:client_openssl_interop_test or after
# lake build tls13-external-client. Requires Bash, OpenSSL 3.5+ and GNU timeout.
set -euo pipefail
export LC_ALL=C

if [[ -n ${TLS_CLIENT_BIN:-} ]]; then
  CLIENT_BIN=$TLS_CLIENT_BIN
elif [[ -n ${TEST_SRCDIR:-} ]]; then
  CLIENT_BIN=$TEST_SRCDIR/${TEST_WORKSPACE:-_main}/Test/tls_external_client
else
  ROOT=$(cd "$(dirname "$0")/../.." && pwd)
  CLIENT_BIN=$ROOT/.lake/build/bin/tls13-external-client
  [[ -x $CLIENT_BIN ]] || CLIENT_BIN=$ROOT/bazel-bin/Test/tls_external_client
fi
[[ -x $CLIENT_BIN ]] || { echo "Client harness missing: $CLIENT_BIN" >&2; exit 1; }
[[ $CLIENT_BIN == /* ]] || CLIENT_BIN=$PWD/$CLIENT_BIN
echo "[client] client=$CLIENT_BIN"
openssl version
timeout 10 "$CLIENT_BIN" --check-tcp-abort

WORK=$(mktemp -d "${TEST_TMPDIR:-${TMPDIR:-/tmp}}/tls13-client.XXXXXXXX")
SERVER_PID=
CLIENT_PID=
cleanup() {
  local rc=$? pid
  for pid in "$CLIENT_PID" "$SERVER_PID"; do
    if [[ -n $pid ]]; then
      kill "$pid" 2>/dev/null || true
      wait "$pid" || echo "[client] interrupted process $pid exited with status $?" >&2
    fi
  done
  if ((rc != 0)); then
    for log in "$WORK"/{client,server}.log; do
      if [[ -f $log ]]; then
        echo "--- ${log##*/} ---" >&2
        cat "$log" >&2
      fi
    done
  fi
  rm -rf -- "$WORK"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

cd "$WORK"
WORK=$PWD
# A fresh CA signs every leaf. A second, unrelated root tests rejection.
for root in ca other-ca; do
  openssl genpkey -algorithm ED25519 -out "$root.key"
  openssl req -x509 -new -key "$root.key" -out "$root.pem" -days 2 \
    -subj "/CN=tls13-lean-$root" -addext basicConstraints=critical,CA:TRUE \
    -addext keyUsage=critical,keyCertSign,cRLSign
done
openssl genpkey -algorithm ED25519 -out ed25519.key
openssl genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -out p256.key
openssl genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-384 -out p384.key
openssl genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-521 -out p521.key
openssl genrsa -out rsa2048.key 2048
openssl genpkey -algorithm ED25519 -out client.key
for identity in ed25519 p256 p384 p521 rsa2048 client; do
  purpose=serverAuth
  [[ $identity != client ]] || purpose=clientAuth
  openssl req -new -key "$identity.key" -out "$identity.csr" -subj "/CN=$identity" \
    -addext subjectAltName=DNS:localhost -addext basicConstraints=critical,CA:FALSE \
    -addext keyUsage=critical,digitalSignature -addext "extendedKeyUsage=$purpose"
  openssl x509 -req -in "$identity.csr" -CA ca.pem -CAkey ca.key -days 1 \
    -copy_extensions copy -out "$identity.pem"
done

# Keep keys and logs out of the -WWW document root. The FIFO lets us drive
# s_server's interactive commands without a terminal or timing sleeps.
mkfifo commands
exec 3<>commands
mkdir www
cd www
BODY='hello from the OpenSSL interop server'
echo "$BODY" >probe.txt
SERVER_LOG=$WORK/server.log
CLIENT_LOG=$WORK/client.log

fail() { echo "[client] FAIL: $*" >&2; exit 1; }

wait_for_server() {
  local pattern=$1 i
  for ((i=0; i<250; i++)); do
    if grep -Eq "$pattern" "$SERVER_LOG"; then return; fi
    kill -0 "$SERVER_PID" 2>/dev/null || break
    sleep 0.02
  done
  fail "expected s_server output matching $pattern"
}

declare -A suites=(
  [aes128]=TLS_AES_128_GCM_SHA256
  [aes256]=TLS_AES_256_GCM_SHA384
  [chacha20]=TLS_CHACHA20_POLY1305_SHA256
  [all]=TLS_AES_128_GCM_SHA256:TLS_AES_256_GCM_SHA384:TLS_CHACHA20_POLY1305_SHA256
)
declare -A groups=(
  [x25519]=X25519 [p256]=P-256 [p384]=P-384 [p521]=P-521 [hybrid]=X25519MLKEM768
)

start_server() {
  local key=$1 suite=$2 group=$3
  shift 3
  : >"$CLIENT_LOG"
  : >"$SERVER_LOG"
  # Port zero lets the kernel allocate the port. A probe connection would
  # consume our only accept, so read OpenSSL's flushed ACCEPT line instead.
  timeout -k 2 30 openssl s_server -accept 127.0.0.1:0 -naccept 1 -tls1_3 \
    -cert "../$key.pem" -key "../$key.key" -alpn http/1.1 \
    -ciphersuites "${suites[$suite]}" -groups "${groups[$group]}" "$@" \
    <&3 >"$SERVER_LOG" 2>&1 &
  SERVER_PID=$!
  wait_for_server '^ACCEPT '
  PORT=$(sed -nE 's/^ACCEPT 127\.0\.0\.1:([0-9]+).*/\1/p' "$SERVER_LOG")
  [[ $PORT =~ ^[1-9][0-9]*$ ]] || fail "no loopback port in ACCEPT line"
}

start_client() {
  timeout -k 2 20 "$CLIENT_BIN" --port "$PORT" --alpn http/1.1 "$@" >"$CLIENT_LOG" 2>&1 &
  CLIENT_PID=$!
}

finish() {
  local client_rc=0 server_rc=0
  wait "$CLIENT_PID" || client_rc=$?
  CLIENT_PID=
  wait "$SERVER_PID" || server_rc=$?
  SERVER_PID=
  ((client_rc == 0 && server_rc == 0)) || fail "client=$client_rc s_server=$server_rc"
}

check_success() {
  local suite=$1 hrr=$2
  grep -Fxq "CONNECTED suite=${suites[$suite]} alpn=http/1.1 hrr=$hrr" "$CLIENT_LOG" \
    || fail "wrong suite, ALPN or HRR result"
  grep -Eq '^APP_RECV_BYTES [1-9][0-9]*$' "$CLIENT_LOG" || fail "no response bytes"
  grep -Fxq CLOSED_OK "$CLIENT_LOG" || fail "unclean shutdown"
}

run_http() {
  local key=$1 suite=$2 group=$3 retry=${4:-false}
  local -a offer=(--groups "$group")
  if [[ $retry == true ]]; then
    offer=(--groups "x25519,$group" --initial-shares x25519)
  fi
  start_server "$key" "$suite" "$group" -WWW
  start_client --cafile ../ca.pem --suites "$suite" "${offer[@]}" \
    --read-size 7 --http-get /probe.txt --expect "$BODY"
  finish
  check_success "$suite" "$retry"
  echo "[client] PASS HTTP $key ${suites[$suite]} ${groups[$group]} hrr=$retry read-size=7"
}

for key in ed25519 p256 rsa2048; do
  for suite in aes128 aes256 chacha20; do
    run_http "$key" "$suite" x25519
  done
done
run_http p384 aes256 x25519
run_http p521 aes256 x25519
run_http ed25519 aes128 p256
run_http ed25519 aes256 p384
run_http ed25519 aes128 p521
run_http ed25519 aes128 p256 true
run_http ed25519 aes256 p384 true

# Client single-suite selection against a server offering all three suites.
for suite in aes128 aes256 chacha20; do
  start_server ed25519 all x25519 -WWW
  start_client --cafile ../ca.pem --suites "$suite" --groups x25519 \
    --read-size 7 --http-get /probe.txt --expect "$BODY"
  finish
  check_success "$suite" false
  echo "[client] PASS client-selected ${suites[$suite]} against all-suites s_server"
done

# OpenSSL -stateless requires TLS 1.3 cookies (interactive mode; -WWW skips SSL_stateless).
# SSL_stateless(3) rejects a middlebox-compat CCS before CH2, so match `s_client -no_middlebox`.
# Test both cookie-only HRR (matching initial share) and combined cookie + group HRR.
run_stateless() {
  local name=$1 suite=$2 group=$3
  shift 3
  start_server ed25519 "$suite" "$group" -msg -stateless
  start_client --cafile ../ca.pem --suites "$suite" --no-middlebox --read-size 7 "$@" \
    --send "client-${name}\r\n" --expect "server-${name}"
  wait_for_server "client-${name}"
  printf 'server-%s\n' "$name" >&3
  finish
  check_success "$suite" true
  grep -Fq 'cf 21 ad 74 e5 9a 61 11 be 1d' "$SERVER_LOG" \
    || fail "missing HelloRetryRequest sentinel in stateless trace ($name)"
  grep -Fxq 'DELAY' "$SERVER_LOG" \
    || fail "missing stateless DELAY marker ($name)"
  echo "[client] PASS OpenSSL -stateless $name"
}
run_stateless cookie-only aes128 x25519 --groups x25519
run_stateless cookie-p384 aes256 p384 --groups x25519,p384 --initial-shares x25519
# OpenSSL 3.4+ supports `list -tls-groups`; fail hard if the probe itself errors.
if openssl list -help 2>&1 | grep -q -- "-tls-groups"; then
  tls_groups=$(openssl list -tls-groups -tls1_3) || fail 'openssl list -tls-groups -tls1_3 failed'
else
  tls_groups=""
fi
if [[ :$tls_groups: == *:X25519MLKEM768:* ]]; then
  run_http ed25519 aes128 hybrid
  run_http ed25519 aes128 hybrid true
else
  echo '[client] SKIP X25519MLKEM768 unavailable in host OpenSSL'
fi

# Interactive mode prints the exporter. Wait for that handshake to complete
# before requesting KeyUpdate, then wait for decrypted client data before
# sending the reply. Only the client initiates closure (s_server's q drops TCP).
label=EXPORTER-tls13-lean-interop
start_server ed25519 aes256 x25519 -msg -keymatexport "$label" -keymatexportlen 32
start_client --cafile ../ca.pem --groups x25519 --suites aes256 \
  --export-label "$label" --export-len 32 --expect-key-update \
  --send 'client-after-update\r\n' --expect server-after-update
wait_for_server 'Keying material: '
printf 'K\n' >&3
wait_for_server 'client-after-update'
printf 'server-after-update\n' >&3
finish
check_success aes256 false
grep -Fxq KEY_UPDATE_OK "$CLIENT_LOG" || fail "client missed KeyUpdate"
grep -Eq '^<<< .* KeyUpdate$' "$SERVER_LOG" || fail "OpenSSL missed the KeyUpdate response"
echo '[client] PASS OpenSSL KeyUpdate and bidirectional data under updated keys'
server_hex=$(awk '$1=="Keying" && $2=="material:" {print $3}' "$SERVER_LOG")
client_hex=$(awk '$1=="EXPORTER" {print $2}' "$CLIENT_LOG")
[[ $server_hex =~ ^[[:xdigit:]]{64}$ && ${server_hex^^} == "${client_hex^^}" ]] \
  || fail "32-byte exporter mismatch"
echo '[client] PASS 32-byte exporter matches OpenSSL'

start_server ed25519 aes256 x25519 -msg -keymatexport "$label" -keymatexportlen 32
start_client --cafile ../ca.pem --groups x25519 --suites aes256 \
  --export-label "$label" --export-len 32 --expect-peer-key-update \
  --send 'client-after-peer-update\r\n' --expect server-after-peer-update
wait_for_server 'Keying material: '
printf 'k\n' >&3
wait_for_server 'client-after-peer-update'
printf 'server-after-peer-update\n' >&3
finish
check_success aes256 false
grep -Fxq KEY_UPDATE_OK "$CLIENT_LOG" || fail "client missed unilateral KeyUpdate"
grep -Eq '^>>> .* KeyUpdate$' "$SERVER_LOG" || fail "OpenSSL did not send KeyUpdate"
! grep -Eq '^<<< .* KeyUpdate$' "$SERVER_LOG" || fail "client unexpectedly sent reciprocal KeyUpdate"
echo '[client] PASS OpenSSL unilateral KeyUpdate (update_not_requested)'

for suite in aes128 aes256 chacha20; do
  start_server ed25519 "$suite" x25519 -WWW -msg -Verify 1 -CAfile ../ca.pem -verify_return_error
  start_client --cafile ../ca.pem --groups x25519 --suites "$suite" \
    --client-cert ../client.pem --client-key ../client.key --http-get /probe.txt --expect "$BODY"
  finish
  check_success "$suite" false
  grep -Eq '^<<< .* CertificateVerify$' "$SERVER_LOG" || fail "missing client CertificateVerify ($suite)"
  echo "[client] PASS OpenSSL verified Ed25519 client identity (${suites[$suite]})"
done

# s_server exits normally after its single accept even for a rejected
# handshake. Confirm that it received the exact fatal alert over the wire.
reject() {
  local reason=$1
  shift
  start_server ed25519 aes128 x25519 -WWW -msg
  start_client --groups x25519 --suites aes128 --expect-alert 42 "$@"
  finish
  grep -Eqx "TLS_ERROR alert=42 msg=TLS bad_certificate: $reason" "$CLIENT_LOG" \
    || fail "wrong rejection reason"
  grep -Eq '^<<< .* fatal bad_certificate$' "$SERVER_LOG" || fail "missing fatal alert on wire"
  echo "[client] PASS alert 42 ($reason)"
}
reject 'server hostname verification failed: certificate subjectAltName does not match the connection DNS name' \
  --cafile ../ca.pem --servername wrong.example
reject 'server trust verification failed: certificate [0-9]+ has no issuer in the presented chain or trust store' \
  --cafile ../other-ca.pem
