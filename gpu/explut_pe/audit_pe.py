"""Check complete PE device translation units, including out-of-line functions."""
import re
import sys
from pathlib import Path


def audit(path):
    source = Path(path).read_text()
    text = re.sub(r"/\*.*?\*/|//[^\n]*", "", source, flags=re.S)
    kernels = re.findall(r"\.entry\s+([\w$]+)", text)
    for stage in ("peSetup", "peKeyGen", "peEnc", "peDec", "peMul"):
        if not any(stage in name for name in kernels):
            raise SystemExit(f"{path}: missing {stage} entry")
    forbidden = re.compile(r"\.(?:f32|f64|cc)\b|\b(?:addc|subc|madc)\b")
    bad = [(n, line) for n, line in enumerate(text.splitlines(), 1) if forbidden.search(line)]
    if bad:
        for n, line in bad[:20]:
            print(f"{path}:{n}: {line.strip()}", file=sys.stderr)
        raise SystemExit(f"{len(bad)} forbidden PTX lines")
    print(f"{path}: {len(kernels)} PE entries, zero f32/f64 and carry-chain instructions")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("usage: audit_pe.py PE.ptx ...")
    for filename in sys.argv[1:]:
        audit(filename)
