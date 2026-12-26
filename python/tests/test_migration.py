"""A synthetic port leaves the original sources intact and closes both premises in Lean."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests"))
from prepare_example import prepare  # noqa: E402

MODULE = "ExampleProject.Migration"


class Migration(unittest.TestCase):
    def test_i03_duplicate_solutions_and_conditional(self):
        with tempfile.TemporaryDirectory(prefix="sigaba-migration-") as tmp:
            base = Path(tmp)
            project = prepare(base / "New project")
            home = base / "home"
            home.mkdir()
            env = dict(PATH="/usr/bin:/bin", LANG="C.UTF-8", HOME=str(home),
                       ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
            old = base / "Original"
            old.mkdir()
            note = old / "choices.md"
            note.write_text("Keep the same implementation and premise schedule.\n")
            for name, proposition, term in (
                ("first", "Spec Fixed Fixed.registry EchoIdentity.data", "EchoIdentity.1"),
                ("second", "EchoIdentity.data.Valid (Registry.initial Fixed.assumptions)", "EchoIdentity.2"),
            ):
                (old / f"{name}.lean").write_text(f"""import ExampleProject.EchoIdentity
open SigabaNeo ExampleProject
theorem solution : {proposition} := {term}
""")
            before = {p: p.read_bytes() for p in old.iterdir()}
            shutil.copy2(note, project)
            shutil.copy2(ROOT / "tests/integration/Migration.lean", project / "ExampleProject")
            (project / "ExampleProject.lean").write_text(f"import {MODULE}\n")

            def lake(*args):
                p = subprocess.run(["lake", *args], cwd=project, capture_output=True,
                                   text=True, timeout=900)
                self.assertEqual(p.returncode, 0, p.stdout[-2000:] + p.stderr[-2000:])

            lake("build")
            for path in sorted(old.glob("*.lean")):
                lake("env", "lean", str(path))

            def cli(status, *args):
                p = subprocess.run([str(ROOT / "bin/sigaba"), *args, "--json"], cwd=project,
                                   capture_output=True, text=True, timeout=960, env=env)
                self.assertEqual(p.returncode, status, p.stdout + p.stderr)
                self.assertEqual(len(p.stdout.splitlines()), 1)
                return json.loads(p.stdout)

            ref = str(base / "reviewed.json")
            snapshot = cli(0, "statement", "snapshot", "--module", "ExampleProject.Fixed",
                           "--problem", "ExampleProject.Fixed", "--out", ref)
            options = ["verify", "--module", MODULE, "--against", ref, "--theorem"]
            bad = cli(1, *options, MODULE + ".pending")
            self.assertEqual((bad["phase"], bad["verdict"]), ("binding", "rejected"), bad)
            self.assertIn("expected a closed submission", bad["diagnostic"])
            self.assertIsNot(bad["approvedProblemMatched"], True)
            good = cli(0, *options, MODULE + ".complete")
            self.assertEqual(good["verdict"], "verified")
            self.assertEqual(good["scope"], "approved_problem")
            self.assertIs(good["approvedProblemMatched"], True)
            self.assertEqual(good["approvalDigest"], snapshot["approvalDigest"])
            self.assertIn("ExampleProject.EchoIdentity", good["replayed"])
            self.assertEqual((project / note.name).read_bytes(), note.read_bytes())
            self.assertEqual({p: p.read_bytes() for p in old.iterdir()}, before)


if __name__ == "__main__":
    unittest.main()
