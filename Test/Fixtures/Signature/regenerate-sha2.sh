#!/usr/bin/env bash
# OpenSSL 3.6 known-answer vectors. Only the certificates are retained.
set -euo pipefail
cd "$(dirname "$0")"
umask 077
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

dates=(-not_before 240101000000Z -not_after 20550101000000Z)
ca=(-addext basicConstraints=critical,CA:TRUE -addext keyUsage=critical,keyCertSign)
openssl genpkey -quiet -algorithm RSA -pkeyopt rsa_keygen_bits:2048 -out "$tmp/root.key"
# OpenSSL limits CN length at issuance. Encode the long string as locality,
# switch the attribute OID to CN, then re-sign the certificate with the CA key.
openssl req -new -x509 -config /dev/null -key "$tmp/root.key" "${dates[@]}" "${ca[@]}" \
  -subj '/L=Trust Authority with a Common Name longer than sixty-four characters for testing' \
  -set_serial 0x80112233445566778899aabbccddeeff00112233 -outform DER -out "$tmp/ca.der"
python3 - "$tmp/ca.der" <<'PY'
import pathlib, sys
f = pathlib.Path(sys.argv[1])
locality = bytes.fromhex("0603550407")
assert f.read_bytes().count(locality) == 2
f.write_bytes(f.read_bytes().replace(locality, bytes.fromhex("0603550403")))
PY
openssl x509 -inform DER -in "$tmp/ca.der" -key "$tmp/root.key" -preserve_dates -out rsa-sha2-root.pem
openssl verify -check_ss_sig -CAfile rsa-sha2-root.pem rsa-sha2-root.pem

openssl req -new -x509 -config /dev/null -newkey ed448 -noenc -keyout "$tmp/legacy.key" \
  "${dates[@]}" "${ca[@]}" -subj /CN=unsupported-Ed448 -set_serial 128 -out ed448-root.pem

openssl genpkey -algorithm ed25519 -out "$tmp/leaf.key"
issue() {
  local serial=$1 hash=$2
  shift 2
  openssl req -new -x509 -config /dev/null -key "$tmp/leaf.key" -CAkey "$tmp/root.key" \
    -CA rsa-sha2-root.pem "${dates[@]}" -subj /CN=sha2.example.test -set_serial "$serial" \
    -addext basicConstraints=critical,CA:FALSE -addext keyUsage=critical,digitalSignature \
    -addext subjectAltName=DNS:sha2.example.test "-$hash" "$@" -out "$tmp/$serial.pem"
  openssl verify -CAfile rsa-sha2-root.pem "$tmp/$serial.pem"
  cat "$tmp/$serial.pem" >> "$tmp/leaves.pem"
}
issue 1 sha384
issue 2 sha512
issue 3 sha384 -sigopt rsa_padding_mode:pss -sigopt rsa_pss_saltlen:48
issue 4 sha512 -sigopt rsa_padding_mode:pss -sigopt rsa_pss_saltlen:64
# Authentic signatures outside the TLS profile, including an otherwise valid
# PSS signature with a short salt and another with a mismatched MGF digest.
issue 5 sha384 -sigopt rsa_padding_mode:pss -sigopt rsa_pss_saltlen:47
issue 6 sha512 -sigopt rsa_padding_mode:pss -sigopt rsa_pss_saltlen:64 -sigopt rsa_mgf1_md:sha384
cat "$tmp/leaves.pem" > rsa-sha2-leaves.pem
