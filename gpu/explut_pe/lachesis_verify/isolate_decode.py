"""Copy the two complete peDecode entries and the PTX module header verbatim."""
from pathlib import Path
import re
import sys


def isolate(source):
    text = Path(source).read_bytes()
    entries = re.findall(rb"^\.visible \.entry [^\n(]+peDecode[^\n(]*\(.*?^\}", text, re.M | re.S)
    if len(entries) != 2 or b"Li4ELi24E" not in entries[0] or b"Li7ELi126E" not in entries[1]:
        raise ValueError("unexpected peDecode inventory")
    preamble = text[:text.index(b"\t// .globl")]
    return preamble + b"\n".join(entries) + b"\n"


if __name__ == "__main__":
    Path(sys.argv[2]).write_bytes(isolate(sys.argv[1]))
