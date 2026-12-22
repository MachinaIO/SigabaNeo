"""Check the new practical Lean declarations against a full Lake build log."""
import re
import subprocess
import sys
from pathlib import Path


def audit(log):
    if "Build completed successfully" not in log:
        raise SystemExit("missing successful Lake build")
    root = Path(__file__).resolve().parents[2] / "AdvancedEncryption/PE/ExpLUT/Practical"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    total = checks = 0
    modules = sorted(root.glob("Finite*.lean")) + sorted(root.glob("Practical*.lean"))
    for path in [*modules, root / "Host.lean"]:
        source = path.read_text()
        exports = re.findall(r"^theorem ([\w.]+)", source, re.M)
        if path.name == "FiniteInstances.lean":
            # Profile certificates imported from Proofs and Width are printed here.
            exports.extend(["small_algOK", "smallNoisy_algOK", "small_width", "smallNoisy_width"])
        printed = re.findall(r"^#print axioms ([\w.]+)", source, re.M)
        if not exports or not all(any(p == e or p.endswith("." + e) for p in printed)
                                  for e in exports):
            raise SystemExit(f"Missing axiom checks in {path.name}")
        reports = re.findall(
            rf"info: PE/ExpLUT/Practical/{re.escape(path.name)}:(\d+):\d+: "
            r"'([\w.]+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", log)
        lines = source.splitlines()
        seen = set()
        for number, name, axioms in reports:
            spelling = lines[int(number) - 1].split()[-1]
            if not name.endswith("." + spelling):
                raise SystemExit(f"Mismatched declaration {name}")
            extra = {item.strip() for item in axioms.split(",") if item.strip()} - allowed
            if extra:
                raise SystemExit(f"{name} uses {extra}")
            seen.add(spelling)
        if seen != set(printed):
            raise SystemExit(f"{path.name} missing reports for {set(printed) - seen}")
        total += len(exports)
        checks += len(seen)
    print(f"Checked {total} exported theorems and {checks-total} definitions")


def audit_modules():
    """Cover all Practical theorem constants, including generated lemmas."""
    project = Path(__file__).resolve().parents[2] / "AdvancedEncryption"
    modules = sorted((project / "PE/ExpLUT/Practical").rglob("*.lean"))
    imports = "".join(
        f"import {'.'.join(path.relative_to(project).with_suffix('').parts)}\n"
        for path in modules
    )
    imports += "import PE.ExpLUT.Practical\n"
    code = imports + """import Lean.Util.CollectAxioms
open Lean
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if !(`PE.ExpLUT.Practical).isPrefixOf name then continue
    modules := modules + 1
    for c in data.constants do
      if let .axiomInfo _ := c then throwError "unexpected axiom {c.name}"
      if let .thmInfo _ := c then
        let deps ← collectAxioms c.name
        for dep in deps do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
            throwError "{c.name} depends on {dep}"
        checked := checked + 1
  if modules != """ + str(len(modules) + 1) + """ then
    throwError "incomplete Practical module coverage ({modules} modules)"
  if checked == 0 then throwError "no theorem constants"
  IO.println s!"Checked {checked} theorem constants across {modules} Practical modules"
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=project, text=True,
                   input=code, check=True)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: audit_equivalence.py [advanced-build.log]")
    if len(sys.argv) == 2:
        audit(Path(sys.argv[1]).read_text())
    else:
        audit(subprocess.check_output(
            ["lake", "--dir", "AdvancedEncryption", "build"],
            cwd=Path(__file__).resolve().parents[2], stderr=subprocess.STDOUT, text=True))
    audit_modules()
