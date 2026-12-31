"""NanoClimb initialization, cache policy and optional offline worker integration."""

import errno
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / "experiments/nanoclimb"
INIT = TOOLS / "init.py"
sys.path[:0] = [str(TOOLS), str(ROOT / "tests")]

import judge  # noqa: E402
from prepare_example import prepare  # noqa: E402
from sigaba_circuit import generate  # noqa: E402
from sigaba_runtime import Failure, digest  # noqa: E402


class Certificates(unittest.TestCase):
    def test_subexponential_cost_and_rejected_evidence(self):
        """A real cost theorem, an extra axiom, and a theorem for a different network."""
        with tempfile.TemporaryDirectory(prefix="nand-cost-") as tmp:
            project = prepare(Path(tmp) / "project")
            path = project / "ExampleProject/EchoCopy.lean"
            source = (TOOLS / "EchoCopy.lean").read_text()

            def cost(candidate):
                path.write_text(candidate)
                return generate(project, "ExampleProject.EchoCopy", "ExampleProject.EchoCopy", 300,
                                submission=True, exact=True)

            report = cost(source.replace("(.add .kappa 1)",
                                         "(.add (.pow2 (.nthRoot 3 (.mul .kappa .kappa))) 1)")
                          .replace("Echo := (κ + 1)",
                                   "let exp := Size.nthRoot 3 (κ * κ)\n"
                                   "    Echo := (Size.pow2 exp + 1)"))
            [algorithm] = report["algorithms"]
            terms = algorithm["terms"]
            self.assertEqual([(t["roots"], t["coefficient"]) for t in terms], [([[2, 3, 1]], 32), ([], 32)])

            # The DSL generates the certificate itself. Check the reporter separately
            # against hand-written submissions with missing or forged certificates.
            raw = source.replace("sigaba submission EchoCopy", "namespace Checked\nsigaba submission EchoCopy")
            raw = raw.split("end ExampleProject")[0] + """end Checked

noncomputable def EchoCopy.data : Submission Fixed Fixed.registry where
  uses := []
  «circuit» := echoCopy
  deps := Checked.EchoCopy.data.deps
  circuits := Compiler.standard
def EchoCopy.target : Prop := Submission.Goal Fixed Fixed.assumptions EchoCopy.data
theorem EchoCopy : EchoCopy.target := Checked.EchoCopy
"""
            with self.assertRaisesRegex(Failure, "missing cost theorem"):
                cost(raw + "end ExampleProject\n")
            goal = 'EchoCopy.data.HasNandCosts [("Echo", 0)]'
            with self.assertRaisesRegex(Failure, "depends on the axiom ExampleProject.unproved"):
                cost(raw + f"axiom unproved : {goal}\n"
                     f"theorem EchoCopy.costs : {goal} := unproved\nend ExampleProject\n")
            with self.assertRaisesRegex(Failure, "must certify ExampleProject.EchoCopy.data.HasNandCosts"):
                cost(raw + """noncomputable def alternate :=
  { EchoCopy.data with circuits := Circuit.Direct.Family.empty }
theorem EchoCopy.costs : alternate.HasNandCosts [("Echo", 0)] :=
  ⟨by decide, .single (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
end ExampleProject
""")


class Commands(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="climb 'space ")
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)
        self.run_dir = self.directory / "run"

    def test_required_arguments_and_fresh_workspace(self):
        options = {"--problem": "Example.Fixed", "--order": "Query"}

        def reject(args):
            env = dict(os.environ, LC_ALL="C", NANOCLIMB_BIN=sys.executable)
            p = subprocess.run([sys.executable, "-I", "-B", INIT, self.run_dir,
                                "--project", self.directory, "--submission", "Example.Answer",
                                *args], cwd=self.directory, capture_output=True, text=True,
                               env=env, timeout=15)
            self.assertEqual(p.returncode, 2, p.stdout + p.stderr)
            return p.stderr

        for flag in options:
            with self.subTest(missing=flag):
                other = [v for k, val in options.items() if k != flag for v in (k, val)]
                self.assertIn("required: " + flag, reject(other))
        valid = [v for pair in options.items() for v in pair]
        for obsolete in ["--require", "--bits", "--workers", "--kappa"]:
            with self.subTest(option=obsolete):
                self.assertIn("unrecognized arguments", reject([*valid, obsolete, "2"]))
        self.assertIn("module name", reject([*valid, "--module", "Invalid/Path"]))
        self.assertFalse(self.run_dir.exists())
        self.run_dir.mkdir()
        sentinel = self.run_dir / "untouched"
        sentinel.write_text("present")
        self.assertIn("File exists", reject(valid))
        self.assertEqual(sentinel.read_text(), "present")

    def test_task_is_bound_to_the_plan(self):
        task = dict(objective=dict(problem="Example.Fixed", order=["Query"]))
        identity = judge.task_id(task)
        task["objective"]["order"] = ["Other"]
        (self.directory / "task.json").write_text(json.dumps(task))
        with self.assertRaisesRegex(ValueError, "changed since init"):
            judge.evaluate(self.directory, identity, self.directory)

    def test_private_imports_and_cleanup_after_failed_build(self):
        cache = self.directory / "cache"
        library = cache / "library"
        library.mkdir(parents=True)
        modules = []
        for name in ("Fixed", "Answer"):
            source = name + ".lean"
            (self.directory / source).write_text(name)
            modules.append(dict(module=name, imports=[], source=source, hash=digest(name.encode())))
            (library / (name + ".olean.private")).write_text(name)
        task = dict(timeout=5, identity={}, jobs=1, modules=modules, keep=["Answer.lean"],
                    objective=dict(problem="Fixed", order=["Query"]), baseline={})
        (cache / "task.json").write_text(json.dumps(task))
        (self.directory / "Answer.lean").write_text("candidate")
        fixed = library / "Fixed.olean.private"

        def fail_build(runtime, scratch, imports, rebuild, **options):
            self.assertEqual([item["module"] for item in rebuild], ["Answer"])
            self.assertEqual((imports / fixed.name).read_text(), "Fixed")
            self.assertFalse((imports / fixed.name).samefile(fixed))
            self.assertFalse((imports / "Answer.olean.private").exists())
            raise ValueError("build failed")

        with (patch.object(judge, "Runtime") as runtime,
              patch.object(judge, "compile_modules", fail_build),
              patch.object(os, "link", side_effect=OSError(errno.EXDEV, "cross-device link")),
              patch.object(tempfile, "tempdir", str(self.directory))):
            runtime.return_value.identity = {}
            with self.assertRaisesRegex(ValueError, "build failed"):
                judge.evaluate(cache, judge.task_id(task), self.directory)
        self.assertFalse(list(self.directory.glob("climb-build-*")))
        self.assertEqual((library / "Answer.olean.private").read_text(), "Answer")

    def test_measure_rejects_replaced_parameters(self):
        objective = dict(problem="Demo.Task", order=["Run"])
        task = dict(objective=objective, module="Demo", submission="Demo.Solution",
                    baseline=dict(parameters=dict(module="Sizes", declaration="Demo.sizes", rates=[])))
        decl = dict(module="Demo", theorem="Demo.Solution", problemModule="Demo.Task",
                    parameters=dict(module="Sizes", declaration="Demo.other", rates=[]))

        class Runtime:
            lean_path = ""

            def run(self, *args, writable, **kwargs):
                (writable["/out"] / "result").write_text(json.dumps(dict(submission=decl)))

        with self.assertRaisesRegex(ValueError, "changed public NAND parameter"):
            judge.measure(Runtime(), self.directory, self.directory, task, self.directory)
        self.assertFalse((self.directory / "ranks.sqlite3").exists())

    def test_module_boundaries_and_cache_invalidation(self):
        modules = []
        for name, imports in [("Def", []), ("Task", ["Def"]), ("Answer.Part", []),
                              ("Helper", ["Answer.Part"]), ("Answer", ["Helper", "Task"])]:
            source = name + ".lean"
            (self.directory / source).write_text(name)
            modules.append(dict(module=name, imports=imports, source=source, hash=digest(name.encode())))
        keep = judge.select_keep(modules, "Answer", "Task", None)
        self.assertEqual(keep, ["Answer.Part.lean", "Answer.lean"])
        for name in ["Task.lean", "Def.lean", "../outside.lean", "absent.lean"]:
            with self.assertRaises(ValueError):
                judge.select_keep(modules, "Answer", "Task", [name])
        # Freezing the declaration of the public sizes also freezes its imports.
        params = dict(module="Helper")
        self.assertEqual(judge.select_keep(modules, "Answer", "Task", None, params), ["Answer.lean"])
        for name in ("Helper.lean", "Answer.Part.lean"):
            with self.assertRaisesRegex(ValueError, "not an editable"):
                judge.select_keep(modules, "Answer", "Task", [name], params)
        task = dict(modules=modules, keep=keep)
        self.assertEqual(judge.changes(task, self.directory), [])
        (self.directory / keep[0]).write_text("edit")
        self.assertEqual([m["module"] for m in judge.changes(task, self.directory)],
                         ["Answer.Part", "Helper", "Answer"])
        (self.directory / "Def.lean").write_text("edit")
        with self.assertRaisesRegex(ValueError, "frozen"):
            judge.changes(task, self.directory)


@unittest.skipUnless(os.environ.get("NANOCLIMB_BIN"), "set NANOCLIMB_BIN for the local integration")
class Native(unittest.TestCase):
    def test_candidate_and_session_resume(self):
        with tempfile.TemporaryDirectory(prefix="climb 'test ") as tmp:
            root = Path(tmp)
            project = prepare(root / "project")
            source = "ExampleProject/EchoCopy.lean"
            shutil.copyfile(TOOLS / "EchoCopy.lean", project / source)
            worker = root / "mock-worker"
            worker.write_text(f"#!{sys.executable}\n" + WORKER)
            worker.chmod(0o700)
            env = dict(PATH=os.environ["PATH"], LANG="C.UTF-8", HOME=tmp,
                       ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")),
                       NANOCLIMB_BIN=str(Path(os.environ["NANOCLIMB_BIN"]).resolve()))
            run = root / "experiment"

            def cli(*command):
                p = subprocess.run(command, cwd=root, env=env, capture_output=True, text=True,
                                   timeout=180)
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                return p

            def native(action, *args):
                p = cli(env["NANOCLIMB_BIN"], action, "--cd", run, *args)
                return json.loads(p.stdout) if action != "run" else None

            init = cli(sys.executable, "-I", "-B", INIT, run, "--project", project, "--problem",
                       "ExampleProject.Fixed", "--submission", "ExampleProject.EchoCopy",
                       "--order", "Echo")
            plan = json.loads(init.stdout)
            self.assertIn("--no-apply", init.stderr)
            self.assertEqual(plan["keep"], [source])
            state = run / ".nanoclimb"
            self.assertFalse((state / "base/.nanoclimb").exists())
            task = json.loads((state / "sigaba/task.json").read_text())
            self.assertNotIn("kappa", task["objective"])
            self.assertNotIn("kappa", task["baseline"])
            terms, = task["baseline"]["values"]
            self.assertEqual([(t["kappa"], t["coefficient"]) for t in terms], [(1, 32), (0, 32)])
            self.assertEqual(task["baseline"]["score"], plan["baseline_score"])
            native("run", "--no-apply", "--nc", worker, "--model", "gpt-6.3-astra",
                   "--legs", "1", "--leg-timeout", "90")
            self.assertLess(native("eval", "--best")["score"], plan["baseline_score"])
            self.assertEqual(native("eval")["score"], plan["baseline_score"])
            [leg] = native("status")["completed_legs"]
            self.assertEqual((leg["turns"], leg["stop_reason"]), (2, "completed"))
            self.assertFalse(list(run.rglob("climb-build-*")))
            for path in (run / source, project / source):
                self.assertEqual(path.read_bytes(), (TOOLS / "EchoCopy.lean").read_bytes())
            shutil.copyfile(state / "best" / source, project / source)
            verdict = cli(ROOT / "bin/sigaba", "verify", "--project", project, "--module",
                          "ExampleProject.EchoCopy", "--theorem", "ExampleProject.EchoCopy", "--json")
            self.assertEqual(json.loads(verdict.stdout)["verdict"], "verified")


# A local protocol fixture exercises NanoClimb's real checkpoint and resume loop.
WORKER = """
import json, os, subprocess, sys
from pathlib import Path
os.chdir(sys.argv[sys.argv.index("-C") + 1])
prompt = sys.stdin.read()
def emit(kind, **payload):
    print(json.dumps(dict(type=kind, payload=payload)), flush=True)
emit("input.accepted", session_id="demo")
path = Path("ExampleProject/EchoCopy.lean")
if "--resume" not in sys.argv:
    path.write_text(path.read_text().replace('.loop "i" (.add .kappa 1) ', '')
                    .replace('(κ + 1) * 32', '32'))
    emit("tool.call", tool="Edit", call_id="edit", arguments={"file_path":str(path)})
    output = subprocess.check_output(["nanoclimb-eval"], text=True)
    rows = (json.loads(line) for line in output.splitlines() if line.startswith("{"))
    def constant(row):
        return row["values"] == [[
            dict(roots=[], logSquared=0, kappa=0, log=0, coefficient=32)]]
    assert any(constant(row) for row in rows), output
else:
    assert sys.argv[sys.argv.index("--resume") + 1] == "demo"
    assert ".loop" not in path.read_text()
emit("model.call.completed", model="gpt-6.3-astra", usage={"input_tokens":10,"output_tokens":5})
emit("run.completed", status="completed")
"""
