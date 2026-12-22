"""Inventory and split the pinned modules for the Lachesis front end."""
from pathlib import Path
import re

from isolate_decode import isolate

STAGES = (
    "Setup Switch Digits Mul Product Helper Lut Factor KeyGen Sample Enc "
    "Companion Dec Decode"
).split()
PRODUCTION = Path("generated/production.ptx")


def entries(path):
    data = path.read_bytes()
    header = data[:data.index(b"\t// .globl")]
    if not all(line in header.splitlines() for line in
               (b".version 9.1", b".target sm_89", b".address_size 64")):
        raise ValueError(f"{path}: unexpected PTX header")
    blocks = re.findall(rb"^\.visible \.entry ([\w$]+)(\(.*?^\})", data, re.M | re.S)
    if len(blocks) != len(re.findall(rb"\.entry\s+", data)):
        raise ValueError(f"{path}: unaccounted entry")
    return [(name.decode(), header + b".visible .entry " + name + body + b"\n")
            for name, body in blocks]


def main():
    pinned = [line.split()[1] for line in Path("artifacts.sha256").read_text().splitlines()]
    if sorted(pinned) != sorted(str(path) for path in Path("ptx").glob("*.ptx")):
        raise ValueError("Mismatch between PTX files and digest inventory")
    expected = [f"_ZN6explut2pe7executeINS0_2PEILi{l}ELi{t}EE{len(stage)+2}pe{stage}EEEvT_i"
                for l, t in [(4, 24), (7, 126)] for stage in STAGES]
    production = entries(PRODUCTION)
    if [name for name, _ in production] != expected:
        raise ValueError("Unexpected production entry order or name")
    if isolate(PRODUCTION) != Path("ptx/dispatch.ptx").read_bytes():
        raise ValueError("Dispatch does not match production")
    other = entries(Path("ptx/preimage.ptx"))[2:]
    if len(other) != 9 or not all("streamKernel" in name for name, _ in other):
        raise ValueError("Unexpected stream entry inventory")
    dest = Path("generated/entries")
    dest.mkdir(exist_ok=True)
    names = []
    for name, data in production + other:
        (dest / f"{name}.ptx").write_bytes(data)
        names.append(name)
    (dest / "names").write_text("\n".join(names) + "\n")


if __name__ == "__main__":
    main()
