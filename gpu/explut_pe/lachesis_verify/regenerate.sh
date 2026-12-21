#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=${EXPLUT_SRC:-..}
mkdir -p generated ptx
flags=(-std=c++17 -O2 -arch=sm_89 -ptx)
nvcc "${flags[@]}" ../core_lachesis.cu -o ptx/core.ptx
if grep -En '\.(f32|f64|cc)\b|\b(addc|subc|madc)\.' ptx/core.ptx; then
    echo "Unexpected floating-point or carry instruction" >&2
    exit 1
fi
nvcc "${flags[@]}" -I"$src" probes.cu -o ptx/probes.ptx
python3 "$src/preimage_tables.py" > generated/preimage_tables.h
nvcc "${flags[@]}" -Igenerated "$src/preimage_check.cu" -o ptx/preimage.ptx
# Discard blank lines after the final closing brace only.
python3 -c 'from pathlib import Path; [p.write_bytes(p.read_bytes().rstrip(b"\n")+b"\n") for p in Path("ptx").glob("*.ptx")]'
sha256sum ptx/*.ptx
