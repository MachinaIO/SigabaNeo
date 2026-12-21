#!/usr/bin/env bash
# Run after verify.sh. The normal path checks all production grids in a
# native differential test, checks each launch against GraphChecks, and runs
# the unchanged Lean replay checker on the setup and decryption checkpoints.
# FULL_LEAN_SEGMENTS=1 also requests all intervening chains (very expensive).
# Each Lean segment starts with a native snapshot, not a Dense.executePrefix
# witness. The native runner alone carries the same heap through all 48 grids.
set -euo pipefail
cd "$(dirname "$0")"
src=${EXPLUT_SRC:-..}
out=generated/full-replay
mkdir -p "$out"
sha256sum -c production.sha256
python3 -B audit_modules.py
lake build ExpLUT ExpLUT.ReplayGraph:dynlib >"$out/build.log" 2>&1 ||
    { tail -80 "$out/build.log"; exit 1; }
python3 "$src/preimage_tables.py" >"$out/preimage_tables.h"
python3 -B compile_replay.py "$out"
# GCC 11+ provides __builtin_clear_padding for the packed job images.
compiler=${CXX:-g++}
(
    cd "$out"
    printf '%s\n' pe*.cpp | xargs -P "${FULL_BUILD_JOBS:-6}" -n 1 \
        "$compiler" -std=c++17 -O1 -Wno-overflow -I../.. -c
)
"$compiler" -std=c++17 -O2 -I"$src" -I"$out" FullReplay.cpp "$out"/pe*.o -o "$out"/full-replay
profiles=(legacy4 small7 noisy7)
abis=()
plans=()
for p in "${profiles[@]}"; do
    "$out"/full-replay "$out" "$p" | tee "$out/$p.log"
    abis+=("$out/$p.abi")
    parts=(setup tail)
    if [[ ${FULL_LEAN_SEGMENTS:-0} == 1 ]]; then
        parts=(setup first branches sample enc online tail)
    fi
    for segment in "${parts[@]}"; do
        plans+=("$out/$p-$segment${p: -1}.plan")
    done
done
lake env lean --run GraphChecks.lean "${abis[@]}" | tee "$out/abi.log"
printf '%s\n' "${plans[@]}" | xargs -P "${REPLAY_JOBS:-3}" -n 1 bash replay.sh |
    tee "$out/replay.log"
echo "Passed ${#profiles[@]} native schedules and ${#plans[@]} Lean replay segments"
