"""Wire compatibility and fail-closed protocol checks, without Lean or a PE input."""

from pathlib import Path
from random import Random
import struct
import subprocess
import sys


def check(exe):
    source = Path("gate.ptx").read_bytes()
    ready = b"\x01"

    def command(*args):
        return b"\x01" + struct.pack("<IIIQQ", *args)

    def run(data, ok, expected):
        job = subprocess.run([exe], input=data, capture_output=True, timeout=90)
        if job.returncode != (0 if ok else 1) or job.stdout != expected:
            raise AssertionError((job.returncode, job.stdout[:12], job.stderr[:300]))

    rng = Random(41499)
    data = bytearray(source)
    output = bytearray(ready)
    for _ in range(256):
        a, x, y = rng.randrange(2), rng.randrange(3), rng.randrange(3)
        codes = [rng.randrange(48) for _ in range(18)]
        rows = [sum(v << (6 * i) for i, v in enumerate(codes[j:j+9])) for j in (0, 9)]
        data.extend(command(a, x, y, *rows))
        output.extend(struct.pack("<Q", codes[a * 9 + x * 3 + y]))
    run(data + b"\x00", True, output)

    # Protocol, text, field range, short read, and missing stop all fail.
    run(source[:-1], False, b"")
    run(source[:-1] + b"!", False, b"")
    for suffix in (b"", b"\x02", b"\x01" + bytes(27)):
        run(source + suffix, False, ready)
    for i, bad in enumerate((2, 3, 3, 1 << 54, 1 << 54)):
        args = [0] * 5
        args[i] = bad
        run(source + command(*args) + b"\x00", False, ready)
    print("Driver checked 256 mixed packets and 10 negative controls")


if __name__ == "__main__":
    check(sys.argv[1])
