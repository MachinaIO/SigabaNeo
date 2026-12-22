#!/usr/bin/env bash
# Use the existing pinned PTX, entry inventory and Lake build from verify.sh.
# Stream byte footprints in memory. Only counts, argument manifests and logs
# are persisted. Set SEPARATION_OUT to a fresh local directory if desired.
set -euo pipefail
cd "$(dirname "$0")"
src=${EXPLUT_SRC:-..}
out=${SEPARATION_OUT:-generated/separation}
mkdir -p "$out"
out=$(realpath "$out")
sha256sum -c production.sha256
python3 "$src/preimage_tables.py" >"$out/preimage_tables.h"
python3 -B compile_replay.py "$out"
compiler=${CXX:-g++}
"$compiler" -std=c++17 -O2 ReplayAccessTest.cpp -o "$out/test"
"$out/test" | tee "$out/controls.log"
here=$PWD
(
    cd "$out"
    printf '%s\n' pe*.cpp | xargs -P "${FULL_BUILD_JOBS:-6}" -n 1 \
        "$compiler" -std=c++17 -O1 -Wno-overflow -I"$here" -c
)
"$compiler" -std=c++17 -O2 -I"$src" -I"$out" FullReplay.cpp "$out"/pe*.o -o "$out/full-replay"
profiles=(legacy4 xor-legacy4 small7 xor-small7 noisy7 xor-noisy7)
abis=()
for profile in "${profiles[@]}"; do
    "$out/full-replay" "$out" "$profile" --access-only | tee "$out/$profile.log"
    abis+=("$out/$profile.abi")
done
lake env lean --run GraphChecks.lean "${abis[@]}" | tee "$out/abi.log"
echo "All six dense schedules passed byte separation and host comparisons"
