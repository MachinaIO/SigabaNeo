"""Exercise the source layout check without a Lean build."""

import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
from check_layout import EXTRA, check  # noqa: E402
from sigaba_release import strip_comments  # noqa: E402


class StandardLibrary(unittest.TestCase):
    def audit(self, sources):
        with tempfile.TemporaryDirectory() as tmp:
            files = {}
            for name, source in sources.items():
                path = Path(tmp, *name.split(".")).with_suffix(".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source)
                files[name] = path
            return "\n".join(check(files))

    def test_cuda_local_includes(self):
        """Check CUDA source dependencies even on runners without nvcc."""
        gpu = ROOT / "SigabaNeoStd/Lattices/GPU"
        for src in gpu.rglob("*.cu*"):
            if src.suffix not in (".cu", ".cuh"):
                continue
            for header in re.findall(r'^\s*#\s*include\s*"([^"]+)"', src.read_text(), re.M):
                self.assertTrue((src.parent / header).is_file(), f"{src}: missing {header}")

    def test_gpu_circuits_do_not_enumerate_inputs(self):
        """Catch full-domain builders early, even in code used only for proofs."""
        std = ROOT / "SigabaNeoStd"
        paths = [std / "GPU/Family.lean", std / "Circuit/IntegerWire.lean",
                 std / "Circuit/FixedCount.lean", ROOT / "AdvancedCryptography/PE/ExpLUT/GPU.lean"]
        for directory in ("Circuit/Unsigned", "Circuit/Staged", "GPU/Staged",
                          "Lattices/GPU/Runtime", "Lattices/GPU/Trapdoor/Circuit"):
            paths.extend((std / directory).rglob("*.lean"))
        # The private selector in Lookup is bounded by the public data bus.
        # Proofs may quantify over Fin (2^n) without generating any gates.
        enumeration = re.compile(
            r"\b(?:List|Array|Finset)\.range\s*\(\s*2\s*\^|"
            r"\b(?:Finset\.univ\.(?:sup|max')|(?:List|Array)\.ofFn)\s*\(?\s*"
            r"fun\s+\w+\s*:\s*(?:Fin\s*\(\s*2\s*\^|BitVec\b)|"
            r"\bBitVec\s+\w+\s*→\s*(?:\w+\.)*Word\b"
        )
        for path in paths:
            code = strip_comments(path.read_text(encoding="utf8"))
            if path != std / "Circuit/Unsigned/Lookup.lean":
                if re.search(r"\bmuxTree\b", code):
                    self.fail(f"{path}: use a selector bounded by the public array size")
            declarations = list(EXTRA.finditer(code))
            for i, decl in enumerate(declarations):
                if decl[1] not in ("def", "abbrev"):
                    continue
                end = declarations[i + 1].start() if i + 1 < len(declarations) else len(code)
                match = enumeration.search(code, decl.start(), end)
                if match:
                    self.fail(f"{path}: review input enumeration in {match[0]!r}")

    def test_declarations(self):
        for kind in ("primitive", "assumption", "oracle", "problem", "submission"):
            with self.subTest(kind=kind):
                for name in ("echo", "Other.Echo"):
                    errors = self.audit({"P.Echo": f"sigaba {kind} {name} where\n"})
                    self.assertIn(f"expected sigaba {kind} Echo", errors)
        self.assertIn("one sigaba", self.audit({
            "P.Pair": "sigaba primitive Pair where\nsigaba problem Pair where\n"}))
        self.assertIn("specific name", self.audit({"P.Submission": "sigaba submission Submission : X where"}))
        self.assertIn("helpers", self.audit({"P.Echo.Echo": "sigaba submission Echo : Id where"}))

    def test_primitive_location_and_contents(self):
        source = "/- sigaba problem Hidden where -/\nsigaba primitive Echo where\n"
        source += "  def blackBox (f : Program) := f\n"
        modules = {"SigabaNeoStd.Primitives": "import SigabaNeoStd.Primitives.Echo",
                   "SigabaNeoStd.Primitives.Echo": source}
        self.assertEqual(self.audit(modules), "")
        self.assertIn("Primitives/Echo.lean", self.audit({"SigabaNeoStd.Crypto.Echo": source}))
        modules["SigabaNeoStd.Primitives.Echo"] += "private def impl := 0\n"
        self.assertIn("move def", self.audit(modules))
        modules["SigabaNeoStd.Primitives.Extra"] = "theorem extra : True := trivial"
        self.assertIn("import exactly", self.audit(modules))
        self.assertIn("only sigaba primitive", self.audit(modules))

    def test_transitive_imports(self):
        modules = {"P.Echo": "import P.Echo.Proof\nsigaba submission Echo : Fixed where",
                   "P.Echo.Proof": "import P.Fixed",
                   "P.Fixed": "import P.Params\nsigaba problem Fixed : Id where",
                   "P.Params": "/- nested /- import P.Echo -/ comment -/\n"}
        self.assertEqual(self.audit(modules), "")
        modules["P.Params"] += "public meta import all P.Echo.Proof\n"
        self.assertIn("P.Fixed -> P.Params -> P.Echo.Proof", self.audit(modules))
        modules["P.Fast"] = "import P.Echo\nsigaba submission Fast : Fixed where"
        self.assertIn("P.Fast -> P.Echo", self.audit(modules))

    def test_core_and_reusable_modules(self):
        errors = self.audit({
            "SigabaNeo.Trusted.Check": "import SigabaNeoStd.Circuit.Run",
            "SigabaNeoStd.Circuit.Run": "import SigabaNeoStd.Crypto.Util",
            "SigabaNeoStd.Crypto.Util": "import SigabaNeoStd.Lattices.PKE.Demo",
            "SigabaNeoStd.Lattices.PKE.Demo": "sigaba submission Demo : Id where",
            "SigabaNeoStd.Machines.Circuit.Old": "import SigabaNeoStd.Foundations.Gone"})
        self.assertIn("SigabaNeo must not import SigabaNeoStd.Circuit.Run", errors)
        self.assertIn("Circuit.Run -> SigabaNeoStd.Crypto.Util -> SigabaNeoStd.Lattices.PKE.Demo", errors)
        self.assertIn("missing library module", errors)
        self.assertIn("Std/Circuit", errors)

    def test_rendering_is_independent_of_the_dsl_and_schemes(self):
        modules = {"SigabaNeo.Trusted.Paper": "",
                   "SigabaNeoDSL.Syntax.Commands": "import SigabaNeo.Trusted.Paper",
                   "SigabaNeoLatex": "import SigabaNeoLatex.Render",
                   "SigabaNeoLatex.Render": "import SigabaNeo.Trusted.Paper",
                   "SigabaNeoStd.Circuit.SubmissionReport": "import SigabaNeoLatex"}
        self.assertEqual(self.audit(modules), "")
        renderer = "SigabaNeoLatex.Render"
        for other in ("SigabaNeo.Trusted.Paper", "SigabaNeoDSL.Syntax.Commands"):
            with self.subTest(layer=other):
                errors = self.audit({**modules, other: f"import {renderer}"})
                self.assertIn(f"{other.split('.')[0]} must not import {renderer}", errors)
        for target in ("SigabaNeoDSL.Syntax.Commands", "SigabaNeoStd.Circuit.SubmissionReport"):
            with self.subTest(target=target):
                errors = self.audit({**modules, renderer: f"import {target}"})
                self.assertIn(f"SigabaNeoLatex must not import {target}", errors)
        self.assertIn("missing library module SigabaNeoLatex.Unknown", self.audit({
            **modules, "P.Client": "import SigabaNeoLatex.Unknown"}))

    def test_standalone_reusable_modules(self):
        scheme = "SigabaNeoStd.Lattices.PKE.Regev"
        files = {"SigabaNeoStd": "import SigabaNeoStd.Lattices",
                 "SigabaNeoStd.Lattices": f"import {scheme}",
                 scheme: f"import {scheme}.Circuit\nsigaba submission Regev : BitPKE where",
                 scheme + ".Circuit": ""}
        self.assertEqual(self.audit(files), "")
        for helper, dependency in (("Crypto.Util", scheme), ("Lattices.Other", scheme + ".Circuit"),
                                   ("Crypto.More", "SigabaNeoStd.Lattices")):
            with self.subTest(module=helper):
                errors = self.audit({**files, "SigabaNeoStd." + helper: "import " + dependency})
                self.assertIn(f"{helper} -> {dependency}", errors)

    def test_source_root_can_share_a_declaration_name(self):
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp, "Echo")
            package.mkdir()
            path = package / "Echo.lean"
            path.write_text("sigaba primitive Echo where")
            self.assertEqual(check({"Echo": path}), [])

    def test_project_command(self):
        result = subprocess.run([sys.executable, "-B", str(ROOT / "python/check_layout.py"),
                                 "--project", str(ROOT / "tests/integration/ExampleProject")],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Layout OK", result.stdout)
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "Echo.lean").write_text("sigaba oracle Other where")
            result = subprocess.run([sys.executable, "-B", str(ROOT / "python/check_layout.py"),
                                     "--project", tmp], capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn("expected sigaba oracle Echo", result.stderr)
            Path(tmp, "SigabaNeoLatex.lean").write_text("def shadow := 0\n")
            result = subprocess.run([sys.executable, "-B", str(ROOT / "python/check_layout.py"),
                                     "--project", tmp], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("would shadow Core", result.stderr)
