#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p generated
sha256sum -c artifacts.sha256
if [[ ! -f generated/production.ptx ]]; then
    src=${EXPLUT_SRC:-..}
    python3 "$src/preimage_tables.py" >generated/preimage_tables.h
    nvcc -std=c++17 -O2 -arch=sm_89 -ptx -Igenerated "$src/explut_pe_check.cu" -o generated/production.ptx
fi
sha256sum -c production.sha256
python3 -B audit_modules.py
if grep -En '\.(f32|f64|cc)\b|\b(addc|subc|madc)\b' ptx/*.ptx generated/production.ptx; then
    echo "PTX instruction audit failed" >&2
    exit 1
fi
for file in ptx/*.ptx generated/production.ptx; do
    ptxas -arch=sm_89 "$file" -o "generated/$(basename "$file" .ptx).cubin"
done
echo "PTX audit and assembly passed"
if grep -En '\b(sorry|admit|native_decide|axiom)\b' ExpLUT/*.lean ExpLUT.lean Decode.lean GridDecode.lean ReplayChecks.lean DensePrefixChecks.lean GraphChecks.lean; then
    echo "Unexpected proof placeholder, native decision or axiom" >&2
    exit 1
fi
lake build ExpLUT SharedIR ExpLUT.FlowFactorReady:dynlib ExpLUT.InitGrid:dynlib \
    ExpLUT.InitRingReference:dynlib ExpLUT.InitRingFormula:dynlib >generated/build.log 2>&1 || { tail -80 generated/build.log; exit 1; }
tail -1 generated/build.log
lake env lean -s 131072 Audit.lean | tee generated/library-audit.log
python3 - <<'PY'
from pathlib import Path
import re
names, checks = [], []
for path in [Path("ExpLUT.lean"), *sorted(Path("ExpLUT").rglob("*.lean"))]:
    text = path.read_text()
    # The generated word-circuit modules have multiple nested namespaces.
    # Audit.lean checks every declaration there, including private lemmas.
    if path.name.startswith("Init"):
        continue
    # Flow modules keep declarations inside their explicit subnamespace.
    ns = "Flow." if re.search(r"^namespace ExpLUT\.Flow$", text, re.M) else ""
    names.extend(ns + n for n in re.findall(r"^(?:theorem|lemma) ([\w.]+)", text, re.M))
    checks.extend(re.findall(r"^#print axioms ([\w.]+)", text, re.M))
names.sort()
if not names or len(names) != len(set(names)) or names != sorted(checks):
    raise SystemExit("Missing axiom checks")
Path("generated/Axioms.lean").write_text("import ExpLUT\n" +
    "".join(f"#print axioms ExpLUT.{name}\n" for name in names))
PY
lake env lean generated/Axioms.lean | tee generated/axioms.log
python3 - <<'PY'
from pathlib import Path
import re
text = Path("generated/axioms.log").read_text()
expected = re.findall(r"^#print axioms ([\w.]+)", Path("generated/Axioms.lean").read_text(), re.M)
results = re.findall(r"^'(ExpLUT\.[\w.]+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$",
                     text, re.M)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if [name for name, _ in results] != expected or any(
        set(row.split(", ")) - allowed for _, row in results if row):
    raise SystemExit("Axiom check failed")
print(f"{len(expected)} exported theorem checks passed")
PY
args=$(python3 -B native_flags.py InitGrid)
mapfile -t plugins <<<"$args"
lake env lean "${plugins[@]}" -s 131072 --run InitCheckAll.lean | tee generated/codeReady.log
for target in InitRingReference:InitRingCheck InitRingFormula:InitRingAll; do
    args=$(python3 -B native_flags.py "${target%:*}")
    mapfile -t plugins <<<"$args"
    lake env lean "${plugins[@]}" -s 131072 --run "${target#*:}.lean" | tee "generated/${target#*:}.log"
done
lake env lean -s 65536 --run Decode.lean
args=$(python3 -B native_flags.py FlowFactorReady)
mapfile -t plugins <<<"$args"
lake env xargs -P "${DECODE_JOBS:-8}" -n 1 lean "${plugins[@]}" -s 131072 --run GridDecode.lean <generated/entries/names
# The replay checker is proved above. These are external concrete runs,
# using the host operators for independent byte comparisons.
src=${EXPLUT_SRC:-..}
mkdir -p generated/replay-checks
"${CXX:-c++}" -std=c++17 -O2 -I"$src" GraphABI.cpp -o generated/replay-checks/abi
generated/replay-checks/abi
lake env lean --run DensePrefixChecks.lean controls
lake env lean --run GraphChecks.lean --fields generated/replay-checks/abi{4,7}-{1,2}
plans=(dense4 dense7 factor16 pefactor4 pefactor7 round gadget16 gadget32768
    transform16 transform32768)
if [[ ${REPLAY_LARGE_FACTOR:-0} == 1 ]]; then
    plans=(factor32768 "${plans[@]}")
    fixtures=generated/replay-extended
else
    plans+=(apply32768)
    fixtures=generated/replay-default
fi
mkdir -p "$fixtures"
python3 "$src/preimage_tables.py" >"$fixtures/preimage_tables.h"
"${CXX:-c++}" -std=c++17 -O2 -I"$fixtures" -I"$src" ReplayFixtures.cpp -o "$fixtures/fixtures"
"$fixtures/fixtures" "$fixtures"
printf "$fixtures/%s.plan\n" "${plans[@]}" |
    xargs -P "${REPLAY_JOBS:-6}" -n 1 bash replay.sh | tee "$fixtures/replay.log"
echo "Passed ${#plans[@]} byte replay plans"
