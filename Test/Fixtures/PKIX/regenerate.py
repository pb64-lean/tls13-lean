"""Generate the signed path and mTLS fixtures using OpenSSL 3.6 and public test keys."""
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
fixtures = here.parent
keys = {name: fixtures / "Identity" / f"{name}-key.pem"
        for name in ("root", "client", "rotated", "server")}
keys.update(p256=fixtures / "ECDSA/p256-vector-sec1.key",
            p384=fixtures / "ECDSA/p384-sec1.key",
            p521=fixtures / "ECDSA/p521-sec1.key",
            rsa=fixtures / "RSA/rsa2048-pkcs1.key")
ca = "basicConstraints=critical,CA:TRUE\nkeyUsage=critical,keyCertSign"
leaf = "basicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature"
policy = "certificatePolicies=critical,1.2.3.4"
require = policy + "\npolicyConstraints=critical,requireExplicitPolicy:0"


def openssl(*args, data=None):
    return check_output(["openssl", *args], input=data)


def issue(serial, subject, key, issuer, extensions, pss=None, sign_options=()):
    public = openssl("pkey", "-in", keys[key], "-pubout", "-outform", "DER")
    if pss:
        # Keep the exact RSA modulus/exponent and restrict this SPKI to one
        # SHA-2 hash, MGF1 hash and salt length (RFC 4055).
        digest = bytes.fromhex("300d06096086480165030402") + bytes([pss]) + b"\x05\0"
        mgf = bytes.fromhex("301a06092a864886f70d010108") + digest
        params = b"\x30\x34\xa0\x0f" + digest + b"\xa1\x1c" + mgf
        params += b"\xa2\x03\x02\x01" + bytes([16 * (pss + 1)])
        assert public[:19] == bytes.fromhex("30820122300d06092a864886f70d0101010500")
        public = bytes.fromhex("30820156304106092a864886f70d01010a") + params + public[19:]
    (temp / "pub.pem").write_bytes(openssl("pkey", "-pubin", "-inform", "DER", data=public))
    (temp / "ext").write_text(extensions + "\nsubjectKeyIdentifier=hash\nauthorityKeyIdentifier=keyid\n")
    signing = (["-CA", issuer[0], "-CAkey", keys[issuer[1]]] if issuer
               else ["-key", keys[key]])
    path = temp / f"{serial}.pem"
    cert = openssl("x509", "-new", "-force_pubkey", temp / "pub.pem", "-subj", "/CN=" + subject,
                   "-set_serial", str(serial), "-extfile", temp / "ext", *signing, *sign_options,
                   "-not_before", "20250101000000Z", "-not_after", "20400101000000Z")
    path.write_bytes(cert)
    bundle.extend(cert)
    return path, key


with TemporaryDirectory() as directory:
    temp = Path(directory)
    bundle = bytearray()
    root = issue(1, "root", "root", None, ca)
    other = issue(2, "other", "client", None, ca)
    constraints = ("nameConstraints=critical,permitted;DNS:example.test,"
                   "permitted;IP:192.0.2.0/255.255.255.0,permitted;URI:example.test,"
                   "permitted;email:example.test,excluded;DNS:deny.example.test,"
                   "excluded;IP:192.0.2.8/255.255.255.255,excluded;email:deny@example.test,"
                   "excluded;URI:blocked.test")
    inter = issue(3, "issuer", "rotated", root, f"{ca}\n{constraints}\n{require}")
    issue(4, "issuer", "rotated", other, ca + "\nextendedKeyUsage=clientAuth")
    issue(5, "issuer", "rotated", root, ca + "\nnameConstraints=critical,"
          "permitted;email:.example.test,permitted;URI:.example.test,excluded;URI:deny.example.test")
    # GeneralSubtree base DNS:x followed by nonzero minimum or explicit maximum.
    for serial, tag in [(6, "80"), (7, "81")]:
        issue(serial, "issuer", "rotated", root,
              ca + f"\n2.5.29.30=critical,DER:30:0a:a0:08:30:06:82:01:78:{tag}:01:01")
    issue(8, "issuer", "rotated", root, ca + "\n" + require +
          "\npolicyMappings=critical,1.2.3.4:1.2.3.5\ninhibitAnyPolicy=critical,0")
    issue(9, "issuer", "rotated", root, ca + "\nnameConstraints=critical,excluded;URI:example.test")
    names = ["DNS:www.example.test,IP:192.0.2.1,email:ok@example.test,URI:https://example.test:443/a",
             "DNS:outside.test", "IP:192.0.3.1", "email:ok@a.example.test", "URI:https://a.example.test",
             "DNS:deny.example.test", "IP:192.0.2.8", "email:deny@example.test",
             "URI:https://deny.example.test", "URI:https://example.test", "email:ok@example.test",
             "URI:https://192.0.2.1", "URI:urn:test:opaque"]
    for serial, san in enumerate(names, 10):
        issue(serial, "leaf", "server", inter, f"{leaf}\n{policy}\nsubjectAltName={san}")
    issue(23, "leaf", "server", inter, leaf + "\ncertificatePolicies=critical,1.2.3.5")
    issue(24, "leaf", "server", inter, leaf + "\ncertificatePolicies=critical,2.5.29.32.0")
    issue(25, "leaf", "server", inter, leaf)
    issue(26, "leaf/emailAddress=ok@sub.example.test", "server", inter, leaf + "\n" + policy)
    for serial, san in enumerate(("DNS:*.example.test", "URI://svc.example.test/test",
                                  "URI:https://bad!.example.test/"), 27):
        issue(serial, "leaf", "server", inter, f"{leaf}\n{policy}\nsubjectAltName={san}")
    # The rollover has the same name, a new key, and a SAN outside root constraints.
    old = issue(30, "rollover", "root", None, ca.replace("TRUE", "TRUE,pathlen:0") +
                "\nnameConstraints=critical,permitted;DNS:example.test")
    new = issue(31, "rollover", "rotated", old, ca + "\nsubjectAltName=DNS:outside.test")
    issue(32, "leaf", "server", new, leaf + "\nsubjectAltName=DNS:ok.example.test")
    issue(33, "rollover", "server", new, leaf + "\nsubjectAltName=DNS:outside.test")
    for serial, subtrees in enumerate(("permitted;DNS:.example.test,excluded;DNS:other.test",
                                      "permitted;DNS:svc.example.test",
                                      "excluded;URI:https://example.test",
                                      "permitted;URI:example.test:443"), 34):
        issue(serial, "issuer", "rotated", root, ca + "\nnameConstraints=critical," + subtrees)
    (here / "paths.pem").write_bytes(bundle)

    bundle = bytearray()
    authority = (fixtures / "Identity/root.pem", "root")
    for serial, name in enumerate(("p256", "p384", "p521", "rsa", "rsa", "rsa", "rsa"), 40):
        issue(serial, "client", name, authority, leaf + "\nextendedKeyUsage=critical,clientAuth,serverAuth\nsubjectAltName=DNS:localhost",
              serial - 43 if serial > 43 else None)
    (here / "clients.pem").write_bytes(bundle)

    # OpenSSL requires the CA and private key OIDs to match at issuance.
    # Sign with a temporary RSAE certificate for the same subject and key.
    issuer = issue(49, "PSS issuer", "rsa", authority, ca)
    bundle = bytearray()
    issue(47, "PSS issuer", "rsa", authority, ca, pss=2)
    issue(48, "client", "client", issuer, leaf + "\nextendedKeyUsage=clientAuth",
          sign_options=("-sha384", "-sigopt", "rsa_padding_mode:pss", "-sigopt", "rsa_pss_saltlen:48"))
    (here / "pss-issuer.pem").write_bytes(bundle)
