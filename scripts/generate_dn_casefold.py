"""Regenerate the RFC 4518 tables in TLS13/X509/PeerUnicode.lean offline."""

from hashlib import sha256
from pathlib import Path
from stringprep import in_table_c8, map_table_b2
from textwrap import wrap
from unicodedata import ucd_3_2_0 as ucd

TARGET = Path(__file__).resolve().parents[1] / "TLS13/X509/PeerUnicode.lean"
BEGIN = "-- BEGIN generated DN tables (scripts/generate_dn_casefold.py)"
END = "-- END generated DN tables"


def case_folding():
    # Python's stringprep uses the host lower() as a fallback. Ignore mappings
    # outside Unicode 3.2 and pin the result to RFC 3454 Appendix B.2.
    folds = {}
    for code in range(0x110000):
        char = chr(code)
        if ucd.category(char) in ("Cn", "Co", "Cs"):
            continue
        folded = map_table_b2(char)
        if folded != char and all(ucd.category(c) != "Cn" for c in folded):
            folds[char] = folded
    data = "\n".join(c + f for c, f in folds.items()).encode()
    assert sha256(data).hexdigest() == "e222bdfb1564027447bd5534ceaa4d3fbe0bb97b4f91c529418e4b782331117c"
    return folds


def mapped(char, category, folds):
    """RFC 4518 §2.2, including the FE00-FE0F variation selectors."""
    code = ord(char)
    if code in (0x00AD, 0x034F, 0x1806, 0x200B, 0xFFFC) or (
        0x180B <= code <= 0x180D or 0xFE00 <= code <= 0xFE0F
    ):
        return ""
    if 9 <= code <= 13 or code == 0x85 or category in ("Zs", "Zl", "Zp"):
        return " "
    if category in ("Cc", "Cf"):
        return ""
    return folds.get(char, char)


def add_range(ranges, code):
    if ranges and ranges[-1][1] + 1 == code:
        ranges[-1] = (ranges[-1][0], code)
    else:
        ranges.append((code, code))


def table(name, rows):
    # Compact strings keep thousands of individual literals out of Lean's
    # elaborator. Decimal records are separated by spaces, fields by commas.
    data = " ".join(",".join(map(str, row)) for row in rows)
    lines = " \\\n    ".join(wrap(data, 94, break_long_words=False))
    return f'private def {name} :=\n  "{lines}"'


def generate():
    folds = case_folding()
    decompositions, classes, compositions, prohibited, marks = [], [], [], [], []
    for code in range(0x110000):
        char = chr(code)
        category = ucd.category(char)
        # RFC 4518 Appendix A is definitive where it differs from Unicode.
        if (category.startswith("M") and code != 0x05BD) or code in (0x094E, 0x094F):
            add_range(marks, code)
        # RFC 3454 A.1, C.3, C.4 and C.5 together are Cn, Co and Cs.
        if category in ("Cn", "Co", "Cs"):
            add_range(prohibited, code)
            continue
        if in_table_c8(char) or code == 0xFFFD:
            add_range(prohibited, code)
        if ccc := ucd.combining(char):
            classes.append((code, ccc))
        if 0xAC00 <= code <= 0xD7A3 or 32 <= code <= 126:
            continue  # Algorithmic Hangul and printable ASCII in Lean.

        # Fuse mapping and full recursive decomposition. Ordering across
        # character boundaries and canonical composition happen at runtime.
        parts = ucd.normalize("NFKD", mapped(char, category, folds))
        if parts != char:
            decompositions.append((code, *map(ord, parts)))

        # Only canonical two-part decompositions that round-trip are eligible
        # for composition. This filters the Unicode composition exclusions.
        pair = ucd.decomposition(char).split()
        if len(pair) == 2 and not pair[0].startswith("<"):
            a, b = (int(part, 16) for part in pair)
            if ucd.normalize("NFC", chr(a) + chr(b)) == char:
                compositions.append((a, b, code))

    return "\n\n".join([
        table("decompositionData", decompositions),
        table("classData", classes),
        table("compositionData", sorted(compositions)),
        table("prohibitedData", prohibited),
        table("markData", marks),
    ])


if __name__ == "__main__":
    before, rest = TARGET.read_text(encoding="utf-8").split(BEGIN)
    _, after = rest.split(END)
    TARGET.write_text(f"{before}{BEGIN}\n{generate()}\n{END}{after}", encoding="utf-8")
