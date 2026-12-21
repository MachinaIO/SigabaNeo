"""Check both preimage entry points and every device function they call."""
import re
import sys
from pathlib import Path

ptx = Path(sys.argv[1]).read_text()
text = re.sub(r"/\*.*?\*/|//[^\n]*", "", ptx, flags=re.S)
for name in ("setupKernel", "preimageKernel"):
    if not re.search(r"\.entry\s+\w*" + name, text):
        sys.exit("missing kernel " + name)
bad = re.compile(r"\.(?:f32|f64)\b|\b(?:addc|subc|madc)\b|\b(?:add|sub|mad)(?:\.\w+)*\.cc\b")
found = [line for line in text.splitlines() if bad.search(line)]
if found:
    print(*found[:20], sep="\n")
    sys.exit(f"{len(found)} forbidden PTX lines")
print("PTX audit passed for setup and SamplePre: zero f32/f64 and carry-chain instructions")
