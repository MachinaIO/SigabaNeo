"""Release metadata, including transitive Std fingerprints and the installed library."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
import sigaba_release as release  # noqa: E402


class Hashes(unittest.TestCase):
    def test_headers_and_comments(self):
        source = ('import A /- nested /- comment -/ -/\n-- import Bad\npublic meta import all B\n'
                  'def a := "-- literal /- too -/" -- gone\ndef c := \'-\'\n')
        self.assertEqual(release.imports_of(source), ["A", "B"])
        text = release.strip_comments(source)
        self.assertIn('"-- literal /- too -/"', text)
        self.assertIn("def c := '-'", text)
        for token in ("gone", "nested", "Bad"):
            self.assertNotIn(token, text)
        self.assertEqual(release.normalize("def a := 1  -- x\n"), "def a := 1\n")
        self.assertNotEqual(release.normalize("  exact h"), release.normalize("    exact h"))

    def test_transitive_std_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            std = root / "SigabaNeoStd"
            std.mkdir()
            (root / "SigabaNeoStd.lean").write_text("import SigabaNeoStd.A\nimport SigabaNeoStd.C\n")
            (std / "A.lean").write_text("import\n  SigabaNeoStd.B\ndef a := 1\n")
            child = std / "B.lean"
            child.write_text("import Mathlib\ndef b := 1\n")
            (std / "C.lean").write_text("def c := 1\n")
            before = release.std_manifest(root)
            child.write_text("import Mathlib\n-- comment\ndef b := 1\n")
            self.assertEqual(before, release.std_manifest(root))
            child.write_text("import Mathlib\ndef b := 2\n")
            after = release.std_manifest(root)
            self.assertEqual({m for m in before if after[m] != before[m]},
                             {"SigabaNeoStd.B", "SigabaNeoStd.A", "SigabaNeoStd"})
            child.write_text("import SigabaNeoStd.A\n")
            with self.assertRaisesRegex(ValueError, "import cycle"):
                release.std_manifest(root)
            child.unlink()
            with self.assertRaisesRegex(ValueError, "does not exist"):
                release.std_manifest(root)

    def test_i04_metadata(self):
        args = [sys.executable, "-I", "-B", str(ROOT / "python/sigaba_release.py"),
                "--tag", "local", "--image", "local-test"]
        with tempfile.TemporaryDirectory() as tmp:
            first = subprocess.check_output(args, cwd=tmp)
            self.assertEqual(first, subprocess.check_output(args, cwd=tmp))
        doc = json.loads(first)
        self.assertEqual(doc["tag"], "local")
        self.assertEqual(doc["image"], "local-test")
        self.assertEqual(doc["leanToolchain"], (ROOT / "lean-toolchain").read_text().strip())
        self.assertIn("SigabaNeoStd", doc["std"])
        self.assertGreater(len(doc["std"]), 100)
        self.assertRegex(doc["fingerprint"], "^[0-9a-f]{64}$")
        self.assertNotIn("dag", release.__dict__)


class StdBuild(unittest.TestCase):
    def test_every_std_module_is_built(self):
        lib = ROOT / ".lake/build/lib/lean"
        missing = [m for m in release.std_manifest()
                   if not (lib / Path(*m.split("."))).with_suffix(".olean").is_file()]
        self.assertEqual(missing, [])
