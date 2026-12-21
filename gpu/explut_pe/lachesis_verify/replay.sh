#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
runner=ReplayChecks.lean
target=ReplayGraph
if [[ ${1:-} == --prefix ]]; then
    runner=DensePrefixChecks.lean
    target=DenseChecked
    shift
fi
# Loading only the replay base would interpret every checked instruction.
# Resolve the local imports in postorder and fail early on a missing build.
args=$(python3 - "$target" <<'PY'
import json
from pathlib import Path
import re
import sys

root = sys.argv[1]
setup = Path(f".lake/build/ir/ExpLUT/{root}.setup.json")
for p in json.loads(setup.read_text())["plugins"]:
    print("--plugin=" + p["path"])
seen = set()


def visit(name):
    if name in seen:
        return
    seen.add(name)
    src = Path("ExpLUT", name + ".lean").read_text()
    for dep in re.findall(r"^import ExpLUT\.(\w+)", src, re.M):
        visit(dep)
    lib = Path(f".lake/build/lib/lean/explut__verify_ExpLUT_{name}.so")
    if not lib.is_file():
        sys.exit(f"missing {lib}, run lake build ExpLUT.{root}:dynlib")
    print("--load-dynlib=" + str(lib))


visit(root)
PY
)
mapfile -t plugins <<<"$args"
lake env lean "${plugins[@]}" -s 131072 --run "$runner" "$@"
