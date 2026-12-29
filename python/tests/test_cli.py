"""Smoke tests for the public command line. No installed client or user state is required."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CLI = [str(ROOT / "bin/sigaba")]


class CommandLine(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="sigaba-cli-")
        self.addCleanup(directory.cleanup)
        self.temp = Path(directory.name)
        self.env = dict(HOME=str(self.temp), PATH="/usr/bin:/bin", LANG="C.UTF-8")

    def run_cli(self, *args, status=0, prefix=CLI):
        result = subprocess.run([*prefix, *args], cwd=self.temp, env=self.env, text=True,
                                capture_output=True, input='{"untrusted":"stdin"}\n', timeout=30)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        if "--json" not in args:
            return result
        self.assertEqual(len(result.stdout.splitlines()), 1, result.stdout)
        value = json.loads(result.stdout)
        self.assertIsInstance(value, dict)
        return value

    def test_help_and_version(self):
        for command in ([], ["verify"], ["statement"], ["statement", "snapshot"],
                        ["statement", "submission"], ["doctor"], ["ledger"],
                        ["ledger", "check-submission"]):
            with self.subTest(command=command):
                text = self.run_cli(*command, "--help").stdout
                self.assertIn("usage:", text)
                self.assertEqual(self.run_cli(*command, "--help", "--json")["help"], text)
        actual = self.run_cli("--json", "--version")
        self.assertEqual(actual, self.run_cli("version", "--json"))
        self.assertEqual(actual["leanToolchain"], (ROOT / "lean-toolchain").read_text().strip())

    def test_ledger_maintenance_is_ci_only(self):
        help_txt = self.run_cli("ledger", "--help").stdout
        self.assertIn("check-submission", help_txt)
        for name in ("audit", "status", "snapshot", "check-append"):
            with self.subTest(name=name):
                self.assertNotIn(name, help_txt)
                error = self.run_cli("ledger", name, "--json", status=2)
                self.assertEqual(error["phase"], "usage")

    def test_usage(self):
        for args in (["verify"], ["verify", "--project", "."], ["unknown"],
                     ["verify", "--module", "A", "--theorem", "n", "--timeout", "nan"],
                     ["verify", "--module", "A", "--theorem", "n", "--jobs", "0"],
                     ["verify", "--module", "A", "--theorem", "n", "-j", "-1"],
                     ["ledger", "check-submission", "--module", "A", "--theorem", "A.x", "--timeout", "nan"],
                     ["ledger", "check-submission", "--module", "A", "--theorem", "A.x", "-j", "0"],
                     ["statement", "submission", "--check", "--theorem", "A.x"],
                     ["statement", "submission", "--check", "--theorem", "A.x",
                      "--module", "A", "--import", "B"]):
            with self.subTest(args=args):
                value = self.run_cli(*args, "--json", status=2)
                self.assertEqual((value["verdict"], value["phase"]), ("error", "usage"))
                self.assertTrue(value["diagnostic"])
        with self.subTest(reason="no implicit package"):
            value = self.run_cli("verify", "--module", "A", "--theorem", "x", "--json", status=2)
            self.assertEqual(value["phase"], "project")

    def test_o01_removed_commands(self):
        help_text = self.run_cli("--help").stdout
        for command in ("orchestrator", "board", "automerge", "skills", "hook", "worker-update"):
            self.assertNotIn(command, help_text)
        # A sentinel represents an old installation. No startup or cleanup routine may touch it.
        old = self.temp / ".sigaba"
        old.mkdir()
        sentinel = old / "unpublished"
        sentinel.write_text("keep")
        for args in [
            ["orchestrator", "start"], ["orchestrator", "resume"], ["board", "--serve"],
            ["automerge"], ["skills", "sync"], ["worker-update"], ["hook", "Stop"],
            ["--repo", "o/r", "--home", str(old), "hook", "SubagentStop"],
            ["--home=/tmp/h", "--repo=o/r", "hook", "PreToolUse"],
            ["verify", "--dag", str(old), "--new", str(old), "--out", "reports"],
            ["verify", "--dag=.", "--reverify", "item", "--out", "-"],
        ]:
            with self.subTest(args=args):
                compatibility = [sys.executable, str(ROOT / "python/sigaba_research.py")]
                legacy = self.run_cli(*args, status=2, prefix=compatibility)
                self.assertIn("removed", legacy.stderr)
                result = self.run_cli(*args, status=2)
                self.assertEqual(result.stdout, "")
                self.assertIn("removed", result.stderr)
                value = self.run_cli(*args, "--json", status=2)
                self.assertEqual(value["phase"], "usage")
                self.assertIn("MIGRATION.md", value["diagnostic"])
                self.assertEqual(set(self.temp.rglob("*")), {old, sentinel})
                self.assertEqual(sentinel.read_text(), "keep")
        for cmd in ("submit", "check", "dev"):
            with self.subTest(old_client=cmd):
                old_client = [sys.executable, str(ROOT / "python/sigaba_neo.py")]
                result = self.run_cli(cmd, str(old), status=2, prefix=old_client)
                self.assertIn("removed", result.stderr)
                self.assertIn("sigaba verify", result.stderr)
                self.assertEqual(set(self.temp.rglob("*")), {old, sentinel})
                self.assertEqual(sentinel.read_text(), "keep")

    def test_o03_runtime_boundary(self):
        import ast
        removed = {"dag", "dag_tools", "dag_verify", "sigaba_orchestrator",
                   "sigaba_board", "sigaba_automerge"}
        active = [ROOT / "bin/sigaba", *(ROOT / "python").glob("sigaba_*.py")]
        for path in active:
            tree = ast.parse(path.read_text())
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    self.assertFalse({a.name.split(".")[0] for a in node.names} & removed, path)
                elif isinstance(node, ast.ImportFrom):
                    self.assertNotIn((node.module or "").split(".")[0], removed, path)
        for name in removed:
            self.assertFalse((ROOT / "python" / f"{name}.py").exists())
        for name in ["DAG_REPO_URL", "templates/dag", "SigabaNeo/Assemble.lean",
                     "SigabaNeo/Platform.lean", ".codex/agents/sigaba-worker.toml"]:
            self.assertFalse((ROOT / name).exists(), name)
        image = (ROOT / "docker/Dockerfile").read_text()
        self.assertIn('ENTRYPOINT ["/core/bin/sigaba"]', image)
        for name in [*removed, "plugin/", "scripts/sigaba", "schemas/"]:
            self.assertNotIn(name, image)
        self.assertNotIn("import dag", (ROOT / ".github/workflows/image.yml").read_text())
        self.assertNotIn("test_dag", (ROOT / ".github/workflows/ci.yml").read_text())

    def test_generate_dsl_target(self):
        args = ["statement", "submission", "--import", "ExampleProject.EchoIdentity",
                "--theorem", "ExampleProject.EchoIdentity"]
        text = self.run_cli(*args).stdout
        self.assertEqual(text, self.run_cli(*args).stdout)
        self.assertIn("SigabaNeo.Submission.Goal _ _ ExampleProject.EchoIdentity.data", text)
        self.assertIn(" := ExampleProject.EchoIdentity\n", text)
        self.assertIn("import ExampleProject.EchoIdentity", text)
        self.run_cli(*args, "--out", "generated.lean")
        self.assertEqual((self.temp / "generated.lean").read_text(), text)
