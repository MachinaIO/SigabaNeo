#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=${EXPLUT_SRC:-..}
mkdir -p generated ptx
flags=(-std=c++17 -O2 -arch=sm_89 -ptx)
nvcc "${flags[@]}" "$src/core_lachesis.cu" -o ptx/core.ptx
nvcc "${flags[@]}" "$src/pe_lachesis.cu" -o ptx/pe.ptx
if grep -En '\.(f32|f64|cc)\b|\b(addc|subc|madc)\.' ptx/core.ptx; then
    echo "Unexpected floating-point or carry instruction" >&2
    exit 1
fi
for probe in probes signed stage digits sampler_step; do
    nvcc "${flags[@]}" -I"$src" "$probe.cu" -o "ptx/$probe.ptx"
done
python3 "$src/preimage_tables.py" > generated/preimage_tables.h
nvcc "${flags[@]}" -Igenerated "$src/preimage_check.cu" -o ptx/preimage.ptx
nvcc "${flags[@]}" -Igenerated "$src/explut_pe_check.cu" -o generated/production.ptx
python3 "$src/audit_pe.py" generated/production.ptx
python3 isolate_decode.py generated/production.ptx ptx/dispatch.ptx
# Discard blank lines after the final closing brace only.
python3 -c 'from pathlib import Path; [p.write_bytes(p.read_bytes().rstrip(b"\n")+b"\n") for p in Path("ptx").glob("*.ptx")]'
sha256sum ptx/*.ptx
