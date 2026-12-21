"""Run identical PE tapes on CPU and GPU. Preserve any decryption failure."""
import argparse
import ast
import difflib
import math
import re
import subprocess
import sys
from pathlib import Path


def diagnostics(log):
    """Recover the centered error from the CRT residues printed on failure."""
    params = (Path(__file__).resolve().parents[2] /
              "AdvancedEncryption/PE/ExpLUT/Practical/Params.lean").read_text()
    for line in log.splitlines():
        if " Enc words=" in line:
            profile = line.split()[0]
        if not line.startswith("FAIL authorized phase residual mod q_i:"):
            continue
        # Both small records use the same basis.
        block = params.split("def small : Params", 1)[1]
        primes = ast.literal_eval(re.search(r"qPrimes := (\[[^\]]+\])", block)[1])
        if profile == "legacy":
            primes = primes[:4]
        residues = list(map(int, line.split(":")[1].split()))
        if len(primes) != len(residues):
            raise ValueError("incomplete CRT residual")
        q = math.prod(primes)
        value = sum(u * (q//l) * pow(q//l, -1, l) for l, u in zip(primes, residues))
        centered = (value + q//2) % q - q//2
        print(f"{profile} centered error = {centered}, q//4 = {q//4}")


def compare(cpu, gpu, mode):
    args = [mode] if mode else []
    results = [subprocess.run([exe, *args], stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True) for exe in (cpu, gpu)]
    host, device = results
    print(host.stdout, end="")
    if host.stdout != device.stdout or host.returncode != device.returncode:
        print(f"host status {host.returncode}, GPU status {device.returncode}", file=sys.stderr)
        sys.stderr.writelines(difflib.unified_diff(host.stdout.splitlines(True),
                                                  device.stdout.splitlines(True), cpu, gpu))
        return False
    print("Host and GPU logs match")
    diagnostics(host.stdout)
    return host.returncode == 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host")
    parser.add_argument("device")
    parser.add_argument("--stress", action="store_true", help="run the padded two-step BP")
    args = parser.parse_args()
    modes = ["--padded"] if args.stress else ["", "--padded-one-step"]
    ok = [compare(args.host, args.device, mode) for mode in modes]
    sys.exit(0 if all(ok) else 1)
