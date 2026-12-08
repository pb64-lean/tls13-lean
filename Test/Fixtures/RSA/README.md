# Disposable public RSA identities

Every private key in this directory is public test data. Never use these keys
to protect real data or identify a deployed service.

The explicit Lean fixture generator invokes the Nix-pinned OpenSSL test tool to
create RSA keys and self-signed `localhost` / `127.0.0.1` server certificates.
`rsa2048` is the ordinary identity; `rsa-mismatch` is a separate identity;
`rsa-multiprime` contains three primes. The smaller identities deliberately
exercise insecure-key and RSA-PSS encoded-message boundaries. Both PKCS#1 and
unencrypted PKCS#8 containers encode each key.

Generation is an explicit maintenance operation, not part of ordinary tests:

```sh
nix-shell --run 'bazel run //lean/Test:tls_rsa_generate --lockfile_mode=error -- "$PWD/lean/Test/tls-rsa-certs"'
```

The generator samples new keys and changes certificate issuance times when it
is run again. Tests consume fixed committed bytes and independently verify key
correspondence and exact modulus bit lengths. No real credentials were copied
into these fixtures.

`rsa-pss-message.bin` is the literal public message
`RSA-PSS independent TLS verifier vector`. The `rsa2048-pss-sha256.sig`,
`rsa2048-pss-sha384.sig`, and `rsa2048-pss-sha512.sig` artifacts were independently
signed by pinned OpenSSL with PSS salt length equal to the selected digest
length. Two corresponding `rsa1025` vectors exercise non-byte-aligned moduli.
Their sampled salts are fixed by committing the signature bytes. The explicit
`--generate-vectors` mode refreshes only these signatures, preserving all keys
and certificates; ordinary tests independently verify every signature.
