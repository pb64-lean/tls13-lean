# Receiving URI reference vectors

`url-parse.tsv` freezes 2946 distinct `net/url.Parse` inputs and their complete
parsed fields, `URL.String` rendering, or exact error bytes from Go 1.24.8.
It includes all 96 distinct inputs extracted from `urltests` and
`TestParseErrors` in that revision's `src/net/url/url_test.go`, followed by
targeted phase-precedence cases and deterministic byte combinations. Every
byte value from 0 through 255 is inserted in path, fragment, host, userinfo
and IPv6-zone positions, including percent-encoded variants. Additional
authority/path/fragment combinations exercise competing errors.

Source test SHA256:
`1e9a41b73a67f7e13005405d551257fa453b92508a02941ec07094ebb6571e55`.
Frozen TSV SHA256:
`cc4d653f24ba00622fb52d7ef352b2ed1edb118baaa8f8a217eeba7582a82e5f`.
The adapted upstream cases retain the Go Authors' BSD-3-Clause license in
`GO-LICENSE`. Expected values came from the pinned Go reference tool, without
calling the Lean parser. The Bazel test consumes only this static corpus using
Lean; it invokes no Go toolchain or generator.

The tab-separated rows begin with hex input and `ok` or `err`. Error rows
contain a third field with the complete hex error. Successful rows contain,
in order: hex rendering, scheme, opaque content, userinfo kind (`none`, `user`,
or `password`), username, password, host, decoded path, raw path, raw query,
decoded fragment, raw fragment, ForceQuery and OmitHost. Every byte-string field
is lowercase hexadecimal; empty fields preserve empty byte strings. The final
two fields are Boolean words.

The reader checks all fields and exact error bytes. It does not assume that
every rendered URI reparses: Go's accepted escaped IPv6-zone brackets can render
to a different bracket interpretation. Certificate SAN admission separately
requires IA5 bytes and certificate-domain lengths; the broader byte corpus
checks the shared parser without relaxing that certificate boundary. This
finite corpus does not establish every possible URL, certificate or TLS case.
