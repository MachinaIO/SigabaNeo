"""Build an independent Lake dependency consumer, including its local helper proofs."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests"))
from prepare_example import prepare  # noqa: E402


class Consumer(unittest.TestCase):
    def test_p01_clean_build(self):
        with tempfile.TemporaryDirectory() as tmp:
            project = prepare(Path(tmp) / "outside project")
            self.assertNotIn(ROOT, project.parents)
            for name in (".git", "dag", "claim.json", "Definitions", ".lake/build"):
                self.assertFalse((project / name).exists())
            build = subprocess.run(["lake", "build"], cwd=project, capture_output=True, text=True)
            self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
            # Inspect the term, not just the import graph. Both constants must be used.
            out = subprocess.run(["lake", "env", "lean", "--stdin"], input="""
import ExampleProject
open Lean in
run_cmd do
  let .thmInfo proof ← getConstInfo ``ExampleProject.result
    | throwError "expected a theorem"
  for n in [``ExampleProject.simple, ``ExampleProject.boundedCost] do
    unless proof.value.getUsedConstants.contains n do
      throwError "proof does not use {n}"
""", cwd=project, capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
