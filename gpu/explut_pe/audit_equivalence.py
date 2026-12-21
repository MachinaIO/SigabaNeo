"""Check the new practical Lean declarations against a full Lake build log."""
import re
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


if __name__ == "__main__":
    audit(Path(sys.argv[1]).read_text())
