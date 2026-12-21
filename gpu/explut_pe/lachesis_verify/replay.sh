#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
runner=ReplayChecks.lean
if [[ ${1:-} == --prefix ]]; then
    runner=DensePrefixChecks.lean
    shift
fi
# Load the same native dependencies as the Lake target in dependency order.
mapfile -t plugins < <(python3 -c 'import json
for p in json.load(open(".lake/build/ir/ExpLUT/Replay.setup.json"))["plugins"]:
    print("--plugin="+p["path"])')
lake env lean "${plugins[@]}" \
    --load-dynlib=.lake/build/lib/lean/explut__verify_ExpLUT_Machine.so \
    --load-dynlib=.lake/build/lib/lean/explut__verify_ExpLUT_Replay.so \
    --load-dynlib=.lake/build/lib/lean/explut__verify_ExpLUT_ReplayGraph.so \
    -s 131072 --run "$runner" "$@"
