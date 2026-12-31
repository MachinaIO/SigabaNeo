"""End-to-end checks. Each invocation uses the real CLI, isolation, compiler and checker."""

from __future__ import annotations

import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "tests"), str(ROOT / "python")]
from prepare_example import prepare  # noqa: E402
from sigaba_project import compile_modules  # noqa: E402
from sigaba_runtime import Failure  # noqa: E402

CLI = [str(ROOT / "bin/sigaba")]
MODULE = "ExampleProject.EchoIdentity"
THEOREM = "ExampleProject.EchoIdentity"
PIN = (ROOT / "lean-toolchain").read_text().strip()
BASIC = """import ExampleProject.Fixed
namespace ExampleProject
open SigabaNeo SigabaNeo.DSL.Tests

noncomputable def EchoIdentity.data : Submission Fixed Fixed.registry where
  uses := []
  «circuit» := idleCircuit
  deps _ := []
  circuits := Circuit.Direct.Family.empty

def EchoIdentity.target : Prop := Submission.Goal Fixed Fixed.assumptions EchoIdentity.data
"""


def replace(path: Path, old: str, new: str):
    source = path.read_text()
    if old not in source:
        raise AssertionError(f"missing {old!r} in {path}")
    path.write_text(source.replace(old, new))


def environment(base: Path):
    home = base / "home"
    temp = base / "scratch"
    home.mkdir()
    temp.mkdir()
    return dict(PATH="/usr/bin:/bin", HOME=str(home), TMPDIR=str(temp), LANG="C.UTF-8",
                ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))


def invoke(test, args, cwd, env, status=0):
    out = subprocess.run([*CLI, *args, "--json"], cwd=cwd, env=env,
                         text=True, capture_output=True, timeout=1000)
    test.assertEqual(out.returncode, status, out.stdout + out.stderr)
    test.assertEqual(len(out.stdout.splitlines()), 1, out.stdout)
    result = json.loads(out.stdout)
    test.assertIsInstance(result, dict)
    test.assertEqual(list(Path(env["TMPDIR"]).iterdir()), [])
    if status:
        test.assertEqual(result["verdict"], "rejected" if status == 1 else "error", result)
        test.assertTrue(result["phase"])
        test.assertTrue(result["diagnostic"])
    return result


class ParallelBuild(unittest.TestCase):
    """Exercise publication boundaries independently of the installed compiler."""

    def setUp(self):
        work = tempfile.TemporaryDirectory(prefix="parallel-build-")
        self.addCleanup(work.cleanup)
        self.scratch = Path(work.name)
        self.library = self.scratch / "modules"
        self.library.mkdir()
        self.items = [dict(module=name, text=name, options={}, imports=imports)
                      for name, imports in (("A", []), ("B", []), ("C", ["A", "B"]))]

    def test_parallel_private_sources_and_frozen_imports(self):
        together = threading.Barrier(2, timeout=10)
        test = self

        class Compiler:
            lean_path = "/lean"

            def run(self, phase, command, *, readonly, writable, search):
                name = Path(command[-1]).stem
                test.assertEqual(phase, "build")
                test.assertEqual(set(readonly), {"/modules", command[-1]})
                test.assertEqual(list(writable), ["/out"])
                if name != "C":
                    together.wait()
                    test.assertEqual(list(readonly["/modules"].iterdir()), [])
                else:
                    test.assertEqual(sorted(p.name for p in readonly["/modules"].iterdir()),
                                     ["A.olean", "B.olean"])
                test.assertEqual(readonly[command[-1]].read_text(), name)
                (writable["/out"] / "unrelated.olean").touch()
                (writable["/out"] / f"{name}.olean").write_text(name)

            def cancel(self):
                together.abort()

        compile_modules(Compiler(), self.scratch, self.library, self.items, approved=False, jobs=2)
        self.assertEqual(sorted(p.read_text() for p in self.library.iterdir()), ["A", "B", "C"])

    def test_failure_stops_siblings_and_publishes_nothing(self):
        started, cancelled = threading.Event(), threading.Event()

        class Compiler:
            lean_path = "/lean"

            def run(self, phase, command, *, readonly, writable, search):
                if command[-1] == "/src/A.lean":
                    if not started.wait(timeout=10):
                        raise AssertionError("sibling never started")
                    raise Failure(phase, "bad source")
                started.set()
                if not cancelled.wait(timeout=10):
                    raise AssertionError("sibling never cancelled")
                (writable["/out"] / "B.olean").touch()

            def cancel(self):
                cancelled.set()

        with self.assertRaisesRegex(Failure, "bad source") as caught:
            compile_modules(Compiler(), self.scratch, self.library, self.items, approved=True, jobs=2)
        self.assertEqual(caught.exception.phase, "approval")
        self.assertTrue(cancelled.is_set())
        self.assertEqual(list(self.library.iterdir()), [])
        self.assertFalse((self.scratch / "module-C").exists())


class ProjectTest(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory(prefix="external-test-")
        self.addCleanup(work.cleanup)
        self.base = Path(work.name)
        self.env = environment(self.base)
        self.project = prepare(self.base / "package with spaces")
        self.src = self.project / "ExampleProject"
        self.result = self.src / "EchoIdentity.lean"

    def verify(self, *extra, project=None, cwd=None, module=MODULE, theorem=THEOREM, status=0,
               statement=False):
        args = ["statement", "submission", "--check", "--import"] if statement else [
            "verify", "--module"]
        args += [module, "--theorem", theorem, *extra]
        if not cwd:
            args += ["--project", str(project or self.project)]
        value = invoke(self, args, cwd or self.base, self.env, status)
        if status == 0:
            self.assertEqual(value["verdict"], "verified")
            self.assertEqual((value["module"], value["theorem"]), (module, theorem))
            self.assertEqual(value["leanToolchain"], PIN)
            self.assertEqual(value["replayedModules"], len(value["replayed"]))
            self.assertIn(module, value["replayed"])
            for name in ("coreDigest", "dependencyDigest", "sourceDigest"):
                self.assertRegex(value[name], "^[0-9a-f]{64}$")
        return value

    def build(self):
        result = subprocess.run(["lake", "build"], cwd=self.project, text=True,
                                capture_output=True, timeout=600)
        self.assertEqual(result.returncode, 0, result.stdout[-1600:] + result.stderr[-1600:])

    def change_lock(self, fn):
        path = self.project / "lake-manifest.json"
        lock = json.loads(path.read_text())
        fn(lock)
        path.write_text(json.dumps(lock))


class FixedCircuit(ProjectTest):
    def test_snapshot_arithmetic_and_document(self):
        examples = ROOT / "SigabaNeoStd/Circuit/Examples"
        for stem in ("FixedProblem", "FixedSubmission"):
            text = (examples / f"{stem}.lean").read_text()
            (self.src / f"{stem}.lean").write_text(text.replace(
                "SigabaNeoStd.Circuit.Examples.FixedProblem", "ExampleProject.FixedProblem"))
        snapshot = self.base / "problem.json"
        document = self.base / "construction.tex"
        invoke(self, ["statement", "snapshot", "--project", str(self.project),
                      "--module", "ExampleProject.FixedProblem", "--problem",
                      "SigabaNeo.Fixed.Example.addAndSample", "--out", str(snapshot)],
               self.base, self.env)
        args = dict(module="ExampleProject.FixedSubmission", theorem="SigabaNeo.Fixed.Example.demo")
        data = self.verify("--against", str(snapshot), "--write-tex", str(document), **args)
        self.assertTrue(data["approvedProblemMatched"])
        self.assertEqual(data["paper"]["index"], 7)
        pages = {p["algorithm"]: p for p in data["paper"]["pages"]}
        self.assertEqual({k: (v["work"], v["coins"]) for k, v in pages.items()},
                         {"Mix": (145, 1), "DoubleSum": (145, 0), "Add": (68, 0), "Twice": (77, 0)})
        self.assertEqual({name for name, page in pages.items() if page["subcircuit"]},
                         {"DoubleSum", "Add", "Twice"})
        self.assertIn(r"\section*{Subcircuits}", document.read_text())
        self.assertIn("NAND", pages["Add"]["trace"])
        self.assertIn("DoubleSum", pages["Mix"]["trace"])
        self.assertIn("Work 145 NAND", document.read_text())
        self.verify("--check-tex", str(document), **args)
        document.write_bytes(document.read_bytes() + b" ")
        bad = self.verify("--check-tex", str(document), status=1, **args)
        self.assertEqual(bad["phase"], "paper")


class External(ProjectTest):
    def test_installed_submission_selection(self):
        module = "SigabaNeoDSL.Tests.Answer"
        theorem = "SigabaNeo.DSL.Tests.Answer"
        args = ["verify", "--module", module, "--theorem", theorem]
        implicit = invoke(self, args, self.base, self.env, 0)
        self.assertEqual(implicit["verdict"], "verified")
        self.assertIn(module, implicit["replayed"])
        self.assertEqual(implicit, self.verify(project=ROOT, module=module, theorem=theorem))
        self.assertEqual(implicit, self.verify(cwd=self.base, module=module, theorem=theorem,
                                               statement=True))
        # Explicit external packages may never fall back to an installed declaration.
        rejected = self.verify(module=module, theorem=theorem, status=2)
        self.assertEqual(rejected["phase"], "resolution")

    def test_parallel_matches_serial(self):
        serial = self.verify()
        parallel = self.verify("--jobs", "2")
        self.assertEqual(parallel, serial)

    def test_p02_p05_i01_o02_fresh_home(self):
        self.assertFalse((self.project / ".git").exists())
        self.assertFalse((self.project / ".lake/build").exists())
        home = Path(self.env["HOME"])
        for name in ("gh", "claude", "agy", "codex"):
            stub = self.base / name
            stub.write_text(f"#!/bin/sh\ntouch '{self.base}/called'\nexit 42\n")
            stub.chmod(0o755)
        self.env["PATH"] = str(self.base) + ":" + self.env["PATH"]
        for args in (["--help"], ["--version"]):
            out = subprocess.run([*CLI, *args], cwd=self.base, env=self.env, capture_output=True)
            self.assertEqual(out.returncode, 0, out.stderr)
        doctor = invoke(self, ["doctor"], self.base, self.env)
        self.assertTrue(doctor["ok"])
        self.assertEqual(doctor["isolation"], "bubblewrap")
        self.assertNotIn("providers", doctor)
        value = self.verify()
        self.assertEqual(value["scope"], "submission")
        self.assertIsNone(value["approvedProblemMatched"])
        self.assertEqual(value["problem"], "ExampleProject.Fixed")
        self.assertEqual(set(value["axioms"]), {"propext", "Classical.choice", "Quot.sound"})
        self.assertTrue({"ExampleProject.Parameters", "ExampleProject.Lemmas",
                         "ExampleProject.Fixed", "SigabaNeoDSL"}.issubset(value["replayed"]))
        self.result.write_text(BASIC + "\ntheorem EchoIdentity : EchoIdentity.target := by sorry\n")
        rejected = self.verify(status=1)
        self.assertEqual(rejected["phase"], "axioms", rejected)
        self.assertIn("sorryAx", rejected["diagnostic"])
        self.assertFalse((self.base / "called").exists())
        self.assertFalse((self.project / ".lake/build").exists())
        self.assertFalse((home / ".sigaba").exists())

    def test_p04_custom_lean_config_nested(self):
        directory = self.project / "src"
        directory.mkdir()
        self.src.rename(directory / self.src.name)
        (self.project / "ExampleProject.lean").rename(directory / "ExampleProject.lean")
        (self.project / "lakefile.toml").unlink()
        secret = self.base / "host secret"
        secret.write_text("private")
        marker = self.base / "outside"
        (self.project / "lakefile.lean").write_text(f"""import Lake
open Lake DSL
run_cmd do
  if (← System.FilePath.pathExists {json.dumps(str(secret))}) then
    IO.FS.writeFile {json.dumps(str(marker))} "exposed"
  if (← IO.getEnv "SIGABA_PRIVATE").isSome then throwError "unexpected environment"
  if (← System.FilePath.pathExists "/run/docker.sock") then throwError "host socket"
  if (← System.FilePath.pathExists "/proc/1/environ") then throwError "unexpected procfs"
  IO.println "untrusted stdout"
package ExampleProject where
  srcDir := "src"
require SigabaNeo from {json.dumps(str(ROOT))}
@[default_target] lean_lib ExampleProject
""")
        self.env["SIGABA_PRIVATE"] = "outside only"
        value = self.verify(cwd=directory / self.src.name, statement=True)
        self.assertIn("ExampleProject.Lemmas", value["replayed"])
        self.assertFalse(marker.exists())
        self.assertEqual(secret.read_text(), "private")

    def test_p04_toml_options_and_directory(self):
        lib = self.project / "lib"
        lib.mkdir()
        self.src.rename(lib / "ExampleProject")
        (self.project / "ExampleProject.lean").rename(lib / "ExampleProject.lean")
        with (self.project / "lakefile.toml").open("a") as f:
            f.write('\nsrcDir = "lib"\nleanOptions = {autoImplicit = false, trace.profiler.output = "abc"}\n')
        path = lib / "ExampleProject/EchoIdentity.lean"
        with path.open("a") as f:
            f.write("""
run_cmd do
  let val := (← Lean.getOptions).get `trace.profiler.output ""
  unless val == "abc" do throwError s!"unexpected option value: {val} (len {val.length})"
""")
        value = self.verify(cwd=lib)
        self.assertEqual(value["problem"], "ExampleProject.Fixed")
        # String options must not be double-quoted when passed to Lean.
        from sigaba_project import _options
        self.assertEqual(
            _options({"autoImplicit": False, "maxHeartbeats": 400000, "trace.profiler.output": "abc"}),
            ["-DautoImplicit=false", "-DmaxHeartbeats=400000", "-Dtrace.profiler.output=abc"],
        )
        # A true theorem would elaborate if the verifier silently dropped the Lake option.
        with path.open("a") as f:
            f.write("\ntheorem shouldNotElaborate (x : UnknownType) : x = x := rfl\n")
        bad = self.verify(cwd=lib, status=1)
        self.assertEqual(bad["phase"], "build", bad)
        self.assertIn("UnknownType", bad["diagnostic"])

    def test_reject_misnamed_submission(self):
        replace(self.result, "sigaba submission EchoIdentity", "sigaba submission echoIdentity")
        bad = self.verify(status=1)
        self.assertEqual(bad["phase"], "build")
        self.assertIn("matching the file name", bad["diagnostic"])
        self.assertIn("EchoIdentity.lean", bad["diagnostic"])

    def test_p06_same_names_different_implementations(self):
        original = self.verify()
        second = prepare(self.base / "another")
        path = second / "ExampleProject/EchoIdentity.lean"
        replace(path, "import ExampleProject.Fixed", "import ExampleProject.Fixed\n"
                "import SigabaNeoStd.Circuit.Direct.Compiler.Program")
        replace(path, "sigaba submission", """open SigabaNeo SigabaNeo.Circuit.Direct

/-- Another circuit whose `Echo` algorithm does nothing. -/
def otherCircuit : Circuit.Implementation where
  name := "other"
  buffers := []
  algorithms := [{ name := "Echo", inputs := [], outputs := [], body := .seq [.seq []] }]

sigaba submission""")
        replace(path, "implementation := idleCircuit", """implementation := otherCircuit
  circuits := Compiler.standard""")
        replace(path, "  proof", """  proof
    realized := Compiler.standard_correct otherCircuit (by
      simp [Compiler.SupportedProgram, Compiler.Subprograms, otherCircuit,
        Compiler.Supported, Compiler.SupportedList]) (by decide)""")
        other = self.verify(project=second)
        self.assertNotEqual(original["sourceDigest"], other["sourceDigest"])
        self.assertEqual(original["problem"], other["problem"])
        self.assertNotIn("otherCircuit", self.result.read_text())

    def test_v07_stale_build_and_report(self):
        self.build()
        stale = self.project / ".lake/build/lib/lean/ExampleProject/EchoIdentity.olean"
        before = stale.read_bytes()
        previous = self.verify()
        (self.project / "result.json").write_text(json.dumps(previous))
        self.result.write_text(BASIC + "\naxiom fake : EchoIdentity.target\n"
                               "theorem EchoIdentity : EchoIdentity.target := fake\n")
        bad = self.verify(status=1)
        self.assertNotEqual(previous["sourceDigest"], bad["sourceDigest"])
        self.assertIn("ExampleProject.fake", bad["diagnostic"])
        self.assertEqual(stale.read_bytes(), before)
        self.assertEqual(json.loads((self.project / "result.json").read_text()), previous)

    def test_v07_frozen_import_and_forged_output(self):
        replace(self.result, "namespace ExampleProject", """
run_cmd do
  IO.println "untrusted output"
  IO.FS.writeFile "/out/result.json" "{\\"verdict\\":\\"verified\\"}"
  IO.FS.writeFile "/modules/ExampleProject/Fixed.olean" "replacement"

namespace ExampleProject""")
        blocked = self.verify(status=1)
        self.assertEqual(blocked["phase"], "build", blocked)
        self.assertIn("Fixed.olean", blocked["diagnostic"])
        self.assertRegex(blocked["diagnostic"].lower(), "read.only|permission denied")


class Approved(ProjectTest):
    @classmethod
    def setUpClass(cls):
        work = tempfile.TemporaryDirectory(prefix="approved-")
        cls.addClassCleanup(work.cleanup)
        base = Path(work.name)
        source = prepare(base / "reviewed")
        cls.snapshot = base / "problem.json"
        cls.options = ["--against", str(cls.snapshot)]
        args = ["statement", "snapshot", "--project", str(source), "--module", "ExampleProject.Fixed",
                "--problem", "ExampleProject.Fixed", "--out", str(cls.snapshot)]
        cls.reference = invoke(unittest.TestCase(), args, base, environment(base))
        # The original workspace and all of its artifacts can disappear.
        shutil.rmtree(source)

    def test_installed_example_rejects_external_options(self):
        for options in (self.options, ["--dependency", f"Other={self.base}"]):
            with self.subTest(option=options[0]):
                bad = self.verify(*options, cwd=self.base, status=2,
                                  module="SigabaNeoStd.Lattices.PKE.Regev",
                                  theorem="SigabaNeo.Lattices.PKE.Regev")
                self.assertEqual(bad["phase"], "selection")
                self.assertIn("require an external project", bad["diagnostic"])

    def test_v01_v05_p03_ordinary_edits(self):
        approved = self.verify(*self.options)
        self.assertEqual(approved["scope"], "approved_problem")
        self.assertIs(approved["approvedProblemMatched"], True)
        self.assertEqual(approved["approvalDigest"], self.reference["approvalDigest"])
        self.assertEqual(approved["problemModule"], "ExampleProject.Fixed")
        helper = self.src / "Lemmas.lean"
        unused = self.src / "Unused.lean"
        unused.write_text("example : True := trivial\n")
        self.build()
        # A new proof module may also reuse library modules outside the fixed problem.
        first = helper.read_text().split("end ExampleProject")[0]
        (self.src / "Proof.lean").write_text(
            "import SigabaNeo\nimport SigabaNeo.Standings\nimport SigabaNeoStd.Encode.Enum\n"
            + first.replace("theorem simple", "theorem renamed") + "\nend ExampleProject\n")
        replace(helper, "theorem simple : True := trivial", "")
        replace(self.result, "import ExampleProject.Lemmas",
                "import ExampleProject.Proof\nimport ExampleProject.Lemmas")
        replace(self.result, "↦ simple", "↦ renamed")
        unused.unlink()
        self.build()
        edited = self.verify(*self.options, "--jobs", "2")
        self.assertNotEqual(approved["sourceDigest"], edited["sourceDigest"])
        self.assertEqual(approved["approvalDigest"], edited["approvalDigest"])
        for module in ("ExampleProject.Proof", "SigabaNeoDSL", "SigabaNeoStd.Encode.Enum",
                       "SigabaNeo.Standings", "SigabaNeoDSL.Vocab.NandCosts"):
            self.assertIn(module, edited["replayed"])
        self.assertNotIn("SigabaNeo.Trusted.Submission", edited["replayed"])

    def test_v02_transitive_change(self):
        replace(self.src / "Parameters.lean", "Bool", "Fin 2")
        different = self.verify(*self.options, status=1)
        self.assertEqual(different["phase"], "approval")
        self.assertIn("ExampleProject.Parameters", different["diagnostic"])
        self.assertIs(different["approvedProblemMatched"], False)
        self.assertIsNone(self.verify()["approvedProblemMatched"])

    def test_v02_different_problem(self):
        (self.src / "Changed.lean").write_text("""import ExampleProject.Fixed
namespace ExampleProject
open SigabaNeo.DSL.Tests

sigaba problem Changed : Example where
  Msg := Fin 2
  implementation := ?
end ExampleProject
""")
        replace(self.result, "import ExampleProject.Fixed", "import ExampleProject.Changed")
        replace(self.result, "EchoIdentity : Fixed", "EchoIdentity : Changed")
        self.assertEqual(self.verify()["problem"], "ExampleProject.Changed")
        mismatch = self.verify(*self.options, status=1)
        self.assertEqual(mismatch["phase"], "approval")
        self.assertIn("found ExampleProject.Changed", mismatch["diagnostic"])

    def test_v06_bad_snapshot(self):
        ref = json.loads(self.snapshot.read_text())
        ref["modules"][0]["text"] += "-- altered"
        path = self.base / "altered"
        path.write_text(json.dumps(ref))
        result = self.verify("--against", str(path), status=2)
        self.assertEqual(result["phase"], "approval")
        self.assertIn("checksum", result["diagnostic"])


class Binding(ProjectTest):
    def test_compiler_generated_code(self):
        helper = self.src / "Lemmas.lean"
        with helper.open("a") as f:
            f.write("""
inductive TestData | a | b | c (t : TestData)
def testRec : Nat → Nat
  | 0 => 0
  | n+1 => testRec (n / 2) + 1
decreasing_by omega
class inductive TestClass | a | b
""")
        self.verify()
        with helper.open("a") as f:
            f.write("""
def forged (n : Nat) : Nat := n + 1
unsafe def forged._unsafe_rec (n : Nat) : Nat := n
inductive TestProp : Prop | a | b
unsafe def TestProp.ctorIdx._impl : TestProp → Nat := fun _ => 0
@[implemented_by TestProp.ctorIdx._impl] def TestProp.ctorIdx : TestProp → Nat := fun _ => 0
private def privHelper : Nat → Nat := fun n => n
@[implemented_by privHelper] private def privReplaced : Nat → Nat := fun n => n + 1
""")
        bad = self.verify(status=1)
        self.assertEqual(bad["phase"], "replay", bad)
        lines = bad["diagnostic"].splitlines()
        self.assertIn("TestProp.ctorIdx is implemented_by", lines)
        self.assertIn("TestProp.ctorIdx._impl is unsafe", lines)
        self.assertIn("forged._unsafe_rec is unsafe", lines)
        self.assertTrue(any(l.endswith("privReplaced is implemented_by") for l in lines), lines)

    def test_v03_theorem_binding(self):
        for title, body, diagnostic in [
            ("unrelated", "theorem EchoIdentity : True := trivial", "closed submission"),
            ("alias", "theorem EchoIdentity : EchoIdentity.target := Answer", "closed submission"),
            ("open", "theorem EchoIdentity (h : EchoIdentity.target) : EchoIdentity.target := h", "closed submission"),
            ("different_data", "theorem EchoIdentity : EchoIdentity.target := by sorry", "closed submission"),
        ]:
            source = BASIC
            if title == "alias":
                source = source.split("noncomputable def")[0] + """
noncomputable def EchoIdentity.data := Answer.data
def EchoIdentity.target : Prop := Answer.target
"""
            if title == "different_data":
                source = source.replace("def EchoIdentity.target", "noncomputable def another := EchoIdentity.data\n"
                                        "def EchoIdentity.target").replace("Fixed.assumptions EchoIdentity.data",
                                                                     "Fixed.assumptions another")
            with self.subTest(title=title):
                self.result.write_text(source + "\n" + body + "\n")
                value = self.verify(status=1)
                self.assertEqual(value["phase"], "binding", value)
                self.assertIn(diagnostic, value["diagnostic"])
        self.result.write_text("import SigabaNeoDSL.Tests.Examples\n")
        wrong = self.verify(theorem="SigabaNeo.DSL.Tests.Answer", status=1)
        self.assertEqual(wrong["phase"], "binding", wrong)
        self.assertIn("not declared by ExampleProject.EchoIdentity", wrong["diagnostic"])

    def test_v04_forbidden_transitive_and_unfinished(self):
        for prelude, term, reason in [
            ("axiom bad : EchoIdentity.target", "bad", "ExampleProject.bad"),
            ("axiom bad : False\ntheorem hidden : False := bad", "hidden.elim", "ExampleProject.bad"),
            ("theorem missing : False := by sorry", "missing.elim", "sorryAx"),
        ]:
            with self.subTest(term=term):
                self.result.write_text(BASIC + f"\n{prelude}\ntheorem EchoIdentity : EchoIdentity.target := {term}\n")
                self.build()  # ordinary Lean accepts every negative control
                value = self.verify(status=1)
                self.assertEqual(value["phase"], "axioms", value)
                self.assertIn(reason, value["diagnostic"])

    def test_axiom_in_presentation_is_rejected_even_without_dsl(self):
        # Supply the data by hand. The proof of the requirements never refers to the book.
        data = BASIC.replace("noncomputable def EchoIdentity.data",
                             "axiom inventedPaper : False\nnoncomputable def EchoIdentity.data")
        data = data.replace("  deps _ := []", "  deps _ := []\n  paper := False.elim inventedPaper")
        self.result.write_text(data + """
theorem EchoIdentity : EchoIdentity.target := by
  refine ⟨SigabaNeo.DSL.spec_of (u := EchoIdentity.data) (by decide) (by decide)
    (Circuit.Direct.Family.empty_correct idleCircuit (by decide))
    (by decide : Submission.Deterministic EchoIdentity.data) ?_, ?_⟩
  · intro i
    cases i <;> exact fun _ _ _ _ _ => trivial
  · intro i d hd
    exact (List.not_mem_nil hd).elim
""")
        self.build()
        verdict = self.verify(status=1)
        self.assertEqual(verdict["phase"], "axioms", verdict)
        self.assertIn("inventedPaper", verdict["diagnostic"])

    def test_v04_external_local_package(self):
        helper = self.base / "helper library"
        helper.mkdir()
        (helper / "lakefile.toml").write_text(
            'name = "Support"\n[[lean_lib]]\nname = "Support"\n')
        (helper / "lean-toolchain").write_text(PIN + "\n")
        local = helper / "Support.lean"
        local.write_text("theorem pass : True := trivial\n")
        with (self.project / "lakefile.toml").open("a") as f:
            f.write('\n[[require]]\nname = "Support"\npath = "../helper library"\n')
        self.change_lock(lambda lock: lock["packages"].insert(0, dict(
            name="Support", type="path", dir="../helper library", scope="", inherited=False,
            configFile="lakefile.toml", manifestFile="lake-manifest.json")))
        options = ["--dependency", f"Support={helper}"]
        replace(self.result, "import ExampleProject.Fixed", "import ExampleProject.Fixed\nimport Support")
        replace(self.result, "↦ simple", "↦ pass")
        self.assertIn("outside the project", self.verify(status=2)["diagnostic"])
        success = self.verify(*options)
        self.assertIn("Support", success["replayed"])
        local.write_text("axiom externalLeaf : False\ntheorem Support.hidden : False := externalLeaf\n")
        self.result.write_text("import Support\n" + BASIC +
                               "\ntheorem EchoIdentity : EchoIdentity.target := Support.hidden.elim\n")
        self.build()
        bad = self.verify(*options, status=1)
        self.assertEqual(bad["phase"], "axioms", bad)
        self.assertIn("externalLeaf", bad["diagnostic"])
        self.assertNotEqual(bad["dependencyDigest"], success["dependencyDigest"])

    def test_v04_kernel_replay(self):
        # Ordinary compilation can skip its kernel. The checker must reject even an unused
        # false declaration from a required helper module.
        helper = self.src / "Lemmas.lean"
        with helper.open("a") as f:
            f.write("""
open Lean in
set_option debug.skipKernelTC true in
run_meta addDecl (Declaration.thmDecl {
  name := `badKernel, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
""")
        self.build()
        value = self.verify(status=1)
        self.assertEqual(value["phase"], "replay", value)
        self.assertIn("badKernel", value["diagnostic"])


class Setup(ProjectTest):
    def test_v06_environment_errors(self):
        lock = self.project / "lake-manifest.json"
        original = lock.read_bytes()
        toolchain = self.project / "lean-toolchain"
        toolchain.write_text("leanprover/lean4:v0.0.0")
        self.assertIn("toolchain mismatch", self.verify(status=2)["diagnostic"])
        toolchain.write_text(PIN + "\n")
        for error, change in [
            ("Core revision mismatch", lambda pkgs: pkgs[0].update(
                type="git", url="https://github.com/MachinaIO/SigabaNeo.git", rev="a" * 40)),
            ("Core path mismatch", lambda pkgs: pkgs[0].update(dir="/unknown")),
            ("mismatched pinned dependency", lambda pkgs: pkgs[1].update(rev="f" * 40)),
            ("unavailable", lambda pkgs: pkgs.append(
                dict(type="path", name="Absent", dir="missing", configFile="lakefile.toml"))),
            ("duplicate package", lambda pkgs: pkgs.append(pkgs[0])),
        ]:
            with self.subTest(error=error):
                lock.write_bytes(original)
                self.change_lock(lambda doc: change(doc["packages"]))
                value = self.verify(status=2)
                self.assertEqual(value["phase"], "dependencies", value)
                self.assertIn(error, value["diagnostic"])
        lock.write_bytes(original)
        missing = self.verify("--against", str(self.base / "absent.json"), status=2)
        self.assertEqual(missing["phase"], "approval")
        self.assertIn("absent.json", missing["diagnostic"])
        replace(self.project / "lakefile.toml", str(ROOT), "/wrong")
        mismatch = self.verify(status=2)
        self.assertIn("configured path", mismatch["diagnostic"])

    def test_p04_ambiguous_and_missing_modules(self):
        extra = self.project / "lakefile.lean"
        extra.touch()
        self.assertIn("ambiguous Lake configuration", self.verify(status=2)["diagnostic"])
        extra.unlink()
        missing = self.verify(module="ExampleProject.Absent", status=2)
        self.assertIn("missing source", missing["diagnostic"])
        with (self.project / "lakefile.toml").open("a") as f:
            f.write('\n[[lean_lib]]\nname = "Second"\nroots = ["ExampleProject"]\n')
        ambiguous = self.verify(status=2)
        self.assertIn("ambiguous module ownership", ambiguous["diagnostic"])

    def test_v06_undeclared_or_shadowed_core(self):
        config = self.project / "lakefile.toml"
        original = config.read_text()
        config.write_text(original.split("[[require]]")[0] + '[[lean_lib]]\nname = "ExampleProject"\n')
        self.assertIn("must require SigabaNeo", self.verify(status=2)["diagnostic"])
        config.write_text(original + '\n[[lean_lib]]\nname = "SigabaNeo"\n')
        local = self.project / "SigabaNeo"
        local.mkdir()
        (local / "Fake.lean").write_text("def exampleValue : Nat := 2\n")
        replace(self.result, "import ExampleProject.Fixed", "import ExampleProject.Fixed\nimport SigabaNeo.Fake")
        self.assertIn("shadows a pinned library", self.verify(status=2)["diagnostic"])

    def test_transitive_core_and_unicode_names(self):
        from sigaba_project import _check_packages, lean_name, module_name
        self.assertEqual(lean_name("Example.answer₀"), "Example.answer₀")
        self.assertEqual(module_name("Example.Spec"), "Example.Spec")
        self.assertEqual(module_name("ExampleProject.EchoIdentity'"), "ExampleProject.EchoIdentity'")
        roots = {"App": self.base / "app", "Shared": self.base / "shared"}
        entries = {
            "Shared": {"type": "path", "dir": "../shared"},
            "SigabaNeo": {"type": "path", "dir": str(ROOT)},
        }
        plan = {
            "packages": [
                {"name": "App", "declared": "App",
                 "dependencies": [{"name": "Shared", "path": "../shared"}]},
                {"name": "Shared", "declared": "Shared",
                 "dependencies": [{"name": "SigabaNeo", "path": str(ROOT)}]},
            ]
        }
        _check_packages(plan, "App", roots, entries)

    def test_v08_interruption_and_timeout(self):
        before = self.result.read_bytes()
        proc = subprocess.Popen([*CLI, "verify", "--project", str(self.project),
                                 "--module", MODULE, "--theorem", THEOREM, "--json"],
                                cwd=self.base, env=self.env, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, text=True)
        try:
            end = time.monotonic() + 45
            while not list(Path(self.env["TMPDIR"]).glob("sigaba-verify-*/resolution")):
                if proc.poll() is not None or time.monotonic() > end:
                    self.fail("verification did not reach its sandbox")
                time.sleep(0.1)
            proc.send_signal(signal.SIGTERM)
            stdout, stderr = proc.communicate(timeout=15)
            self.assertEqual(proc.returncode, 2, stdout + stderr)
            self.assertEqual(json.loads(stdout)["phase"], "interrupted")
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.communicate()
        self.assertEqual(list(Path(self.env["TMPDIR"]).iterdir()), [])
        result = self.verify("--timeout", "0.4", status=2)
        self.assertIn("timed out", result["diagnostic"])
        self.assertEqual(self.result.read_bytes(), before)

    def test_v08_no_isolation(self):
        # Keep the provisioned Git binary available, hide bubblewrap.
        self.env["PATH"] = str(self.base)
        (self.base / "git").symlink_to(shutil.which("git"))
        (self.base / "python3").symlink_to(sys.executable)
        result = self.verify(status=2)
        self.assertEqual(result["phase"], "isolation", result)
        self.assertIn("bubblewrap", result["diagnostic"])

    def test_v08_unsafe_source(self):
        self.result.unlink()
        self.result.symlink_to(self.base / "host.lean")
        (self.base / "host.lean").write_text("theorem x : True := trivial\n")
        value = self.verify(status=2)
        self.assertEqual(value["phase"], "source", value)
        self.assertIn("unsafe", value["diagnostic"])
