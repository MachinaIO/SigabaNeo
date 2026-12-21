#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p generated
sha256sum -c artifacts.sha256
if grep -En '\.(f32|f64|cc)\b|\b(addc|subc|madc)\.' ptx/*.ptx; then
    echo "PTX instruction audit failed" >&2
    exit 1
fi
for file in ptx/*.ptx; do
    ptxas -arch=sm_89 "$file" -o "generated/$(basename "$file" .ptx).cubin"
done
echo "PTX audit and assembly passed"
if grep -En '\b(sorry|admit|native_decide|axiom)\b' ExpLUT/*.lean ExpLUT.lean Decode.lean; then
    echo "Unexpected proof placeholder, native decision or axiom" >&2
    exit 1
fi
lake build >generated/build.log 2>&1 || { tail -80 generated/build.log; exit 1; }
tail -1 generated/build.log
python3 - <<'PY'
from pathlib import Path
import re
text = "\n".join(p.read_text() for p in sorted(Path("ExpLUT").glob("*.lean")))
names = sorted(re.findall(r"^(?:theorem|lemma) ([\w.]+)", text, re.M))
if not names or len(names) != len(set(names)) or names != sorted(re.findall(r"^#print axioms ([\w.]+)", text, re.M)):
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
results = re.findall(r"'(ExpLUT\.[\w.]+)' depends on axioms: \[(.*?)\]", text)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if [name for name, _ in results] != expected or any(set(row.split(", ")) - allowed for _, row in results):
    raise SystemExit("Axiom check failed")
print(f"{len(expected)} exported theorem checks passed")
PY
lake env lean -s 65536 --run Decode.lean
