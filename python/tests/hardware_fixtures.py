"""Canonical ABI-v1 test payloads and the installed hardware package's git pins."""

import json
import struct
from pathlib import Path


def elf_image(code: bytes, rodata: bytes = b"", entry: int = 0) -> bytes:
    """Build the sectionless ET_DYN file used by the Lean proof fixtures."""
    ro = (4096 + len(code) + 4095) // 4096 * 4096
    header = struct.pack(
        "<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 3, 62, 1, 4096 + entry,
        64, 0, 0, 64, 56, 2 if rodata else 1, 0, 0, 0,
    )
    for flags, start, data in [(5, 4096, code), (4, ro, rodata)]:
        if flags == 5 or data:
            header += struct.pack("<II6Q", 1, flags, start, start, start, len(data), len(data), 4096)
    result = header.ljust(4096, b"\0") + code
    return result.ljust(ro, b"\0") + rodata if rodata else result


def hardware_pins(deps: dict[str, Path]) -> list[dict]:
    root = deps.get("SigabaNeoHardware")
    if root is None:
        return []
    lock = json.loads((root / "lake-manifest.json").read_text())
    return [dict(p, inherited=True) for p in lock["packages"] if p["name"] in {"x86", "x86proofs"}]
