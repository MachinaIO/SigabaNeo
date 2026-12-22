"""Check all preimage entry points and every device function they call."""
import re
import sys
from pathlib import Path

ptx = Path(sys.argv[1]).read_text()
text = re.sub(r"/\*.*?\*/|//[^\n]*", "", ptx, flags=re.S)
for name in ("setupKernel", "preimageKernel", "streamKernel"):
    if not re.search(r"\.entry\s+\w*" + name, text):
        sys.exit("missing kernel " + name)
entries = re.findall(r"\.entry\s+(\w+)", text)
for stage in ("TransformRows", "FactorTile", "ApplyTile", "GadgetTile"):
    for n in (16, 32768):
        if not any(stage in name and f"Lm{n}E" in name for name in entries):
            sys.exit(f"missing {stage} for N={n}")
if not any("RoundTile" in name for name in entries):
    sys.exit("missing shifted CDT kernel")
bad = re.compile(r"\.(?:f32|f64)\b|\b(?:addc|subc|madc)\b|\b(?:add|sub|mad)(?:\.\w+)*\.cc\b")
found = [line for line in text.splitlines() if bad.search(line)]
if found:
    print(*found[:20], sep="\n")
    sys.exit(f"{len(found)} forbidden PTX lines")
print(f"PTX audit passed for {len(entries)} kernels: zero f32/f64 and carry-chain instructions")
