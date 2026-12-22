"""Tests for the unhobbled harness prototypes (sigaba_board, sigaba_automerge, v2 templates)."""

from __future__ import annotations

import contextlib
import io
import json
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

import sigaba_automerge as AM  # noqa: E402
import sigaba_board as B  # noqa: E402
import sigaba_research as R  # noqa: E402
import sigaba_statement as ST  # noqa: E402


class TestSigabaBoard(unittest.TestCase):
    def test_demo_board_markdown_and_json(self):
        with tempfile.TemporaryDirectory() as td:
            board = B.demo_board(Path(td))
            self.assertEqual(board["schema"], "sigaba.board.v1")
            self.assertEqual(board["primitives"][0]["best_cost"], 27)
            md = B.render_markdown(board)
            self.assertIn("PE_BranchingProgram", md)
            self.assertIn("CircularRingLWE", md)
            self.assertIn("PR #41", md)
            self.assertIn("stacked on `design/explut-v3-sketch`", md)
            # Prefix-cache ordering: static standings appear before volatile PRs and timestamp.
            self.assertLess(md.index("## 1. Primitives"), md.index("## 2. Assumptions"))
            self.assertLess(md.index("## 2. Assumptions"), md.index("## 5. Open PRs"))
            self.assertLess(md.index("## 5. Open PRs"), md.index("_Snapshot: HEAD"))

    def test_local_web_ui_endpoints(self):
        with tempfile.TemporaryDirectory() as td:
            state_dir = Path(td)
            import http.server

            # Pick an ephemeral free port.
            sock_srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), http.server.BaseHTTPRequestHandler)
            port = sock_srv.server_address[1]
            sock_srv.server_close()

            th = threading.Thread(
                target=B.serve_ui,
                args=(None, None, None, state_dir, False, True, "127.0.0.1", port),
                daemon=True,
            )
            th.start()
            # Wait briefly for server socket to bind.
            for _ in range(20):
                try:
                    with urllib.request.urlopen(f"http://127.0.0.1:{port}/api/board.json", timeout=1) as r:
                        data = json.loads(r.read().decode())
                        break
                except Exception:
                    time.sleep(0.05)
            else:
                self.fail("local board UI server did not start")

            self.assertEqual(data["schema"], "sigaba.board.v1")

            with urllib.request.urlopen(f"http://127.0.0.1:{port}/", timeout=2) as r:
                html_doc = r.read().decode()
            self.assertIn("Sigaba Board", html_doc)

            # Extract embedded CSRF token from dashboard HTML.
            import re
            m = re.search(r"'X-Sigaba-Token':\s*'([0-9a-f]+)'", html_doc)
            self.assertIsNotNone(m)
            csrf = m.group(1)

            # Cross-origin / missing-token POST must be rejected with 403.
            bad_req = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/policy",
                data=b"evil",
                headers={"Content-Type": "text/plain", "Origin": "https://evil.example"},
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(bad_req, timeout=2)
            self.assertEqual(ctx.exception.code, 403)

            # Same-origin POST with valid CSRF token succeeds.
            req = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/policy",
                data=b"Focus on CircularRingLWE < 128",
                headers={
                    "Content-Type": "text/plain",
                    "Origin": f"http://127.0.0.1:{port}",
                    "X-Sigaba-Token": csrf,
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=2) as r:
                self.assertEqual(json.loads(r.read().decode()), {"ok": True})

            with urllib.request.urlopen(f"http://127.0.0.1:{port}/api/policy", timeout=2) as r:
                self.assertEqual(r.read().decode(), "Focus on CircularRingLWE < 128")


class TestSigabaAutomerge(unittest.TestCase):
    def test_evaluate_pr_rules(self):
        base_pr = {
            "number": 10,
            "isDraft": False,
            "baseRefName": "main",
            "mergeStateStatus": "CLEAN",
            "statusCheckRollup": [{"context": "sigaba/gate", "state": "SUCCESS"}],
        }
        self.assertEqual(AM.evaluate_pr(base_pr)[0], "merge")

        # Substring lookalike must NOT match exact `sigaba/gate`.
        fake_check_pr = {
            **base_pr,
            "statusCheckRollup": [{"context": "other/sigaba/gate-fake", "state": "SUCCESS"}],
        }
        self.assertEqual(AM.evaluate_pr(fake_check_pr)[0], "skip")

        draft_pr = {**base_pr, "isDraft": True}
        self.assertEqual(AM.evaluate_pr(draft_pr)[0], "skip")

        stacked_pr = {**base_pr, "baseRefName": "design/parent"}
        self.assertEqual(AM.evaluate_pr(stacked_pr)[0], "skip")

        behind_pr = {**base_pr, "mergeStateStatus": "BEHIND"}
        self.assertEqual(AM.evaluate_pr(behind_pr)[0], "update")

        failed_pr = {**base_pr, "statusCheckRollup": [{"context": "sigaba/gate", "state": "FAILURE"}]}
        self.assertEqual(AM.evaluate_pr(failed_pr)[0], "skip")

        missing_check_pr = {**base_pr, "statusCheckRollup": []}
        self.assertEqual(AM.evaluate_pr(missing_check_pr)[0], "skip")

    def test_expected_admin_from_config(self):
        with tempfile.TemporaryDirectory() as td:
            dag = Path(td)
            (dag / "meta").mkdir()
            (dag / "meta" / "config.json").write_text(json.dumps({"admin": "alice"}))
            self.assertEqual(AM.expected_admin(dag), "alice")


class TestStatementGenerator(unittest.TestCase):
    def test_deterministic_submission_and_attack(self):
        d1, s1 = ST.generate_submission(
            ["Definitions.Def_P", "Definitions.Def_Impl"], "P", "R", "as", "u"
        )
        d2, s2 = ST.generate_submission(
            ["Definitions.Def_P", "Definitions.Def_Impl"], "P", "R", "as", "u"
        )
        self.assertEqual((d1, s1), (d2, s2))
        self.assertIn("SigabaNeo.Submission.Goal (P) (as) ((u) : SigabaNeo.Submission (P) (R))", s1)
        decl, src = ST.generate_dsl_submission(["Example"], "Example.Solution")
        self.assertIn("SigabaNeo.Submission.Goal _ _ Example.Solution.data", src)
        self.assertIn(f"example : {decl} := Example.Solution", src)
        with self.assertRaises(ValueError):
            ST.generate_dsl_submission(["Example"], "Example.Solution\n#check True")

        da, sa = ST.generate_attack(["Definitions.Def_A"], "A", "shape0", "SigabaNeo.Growth.poly 2")
        self.assertTrue(da.startswith("Target_Attack_"))
        self.assertIn("(A).Attack (shape0) ((SigabaNeo.Growth.poly 2) : SigabaNeo.Growth)", sa)

        dr, sr = ST.generate_refute_premise(["Definitions.Def_A"], "A", "shape0", "SigabaNeo.Growth.exp 1")
        self.assertTrue(dr.startswith("Target_Refute_"))
        self.assertIn("¬ (A).HardAt (shape0) ((SigabaNeo.Growth.exp 1) : SigabaNeo.Growth)", sr)

        bc = ST.generate_bind_check(["Definitions.Def_T"], da, ST.attack_expr("A", "shape0", "SigabaNeo.Growth.poly 2"), "SigabaNeo.Trusted.Assumption")
        self.assertIn(f"example : ({da} : Prop) =", bc)
        self.assertIn(":= rfl", bc)

        # Verify Dag.std_release resolves core manifest even without env/std.json or std tag.
        import dag as D
        with tempfile.TemporaryDirectory() as td:
            empty_dag = Path(td) / "empty"
            (empty_dag / "dag").mkdir(parents=True)
            rel = D.Dag(empty_dag).std_release(None)
            self.assertTrue(len(rel) > 0)


class TestSigabaParkTemplates(unittest.TestCase):
    def test_templates_valid(self):
        tpl = ROOT / "templates" / "dag"
        cfg = json.loads((tpl / "meta" / "config.json").read_text())
        self.assertIn("admin", cfg)
        self.assertIn("env", cfg)
        gate_text = (tpl / ".github" / "workflows" / "gate.yml").read_text()
        self.assertNotIn("GATE_APP_ID", gate_text)
        self.assertNotIn("create-github-app-token", gate_text)
        self.assertIn("pull_request_target", gate_text)
        index_text = (tpl / ".github" / "workflows" / "index.yml").read_text()
        self.assertIn("sigaba_board.py", index_text)
        for removed in ("records.yml", "reverify.yml", "formalpedia.yml"):
            self.assertFalse((tpl / ".github" / "workflows" / removed).exists())


class TestLegacyHookCompat(unittest.TestCase):
    def _run_main(self, argv: list[str], stdin_text: str = "") -> tuple[int, str, str]:
        out = io.StringIO()
        err = io.StringIO()
        fake_stdin = io.StringIO(stdin_text)
        fake_stdin.isatty = lambda: False  # type: ignore[attr-defined]
        with mock.patch.object(sys, "stdin", fake_stdin), \
             contextlib.redirect_stdout(out), \
             contextlib.redirect_stderr(err):
            rc = R.main(argv)
        return rc, out.getvalue(), err.getvalue()

    def test_codex_and_claude_hook_noop(self):
        rc, out, err = self._run_main(
            ["--home", "/tmp/h", "--repo", "o/r", "hook", "PreToolUse"],
            '{"tool_name": "exec_command"}',
        )
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(out), {})
        self.assertEqual(err, "")

    def test_antigravity_hook_noop_allow(self):
        rc, out, err = self._run_main(
            ["--home=/tmp/h", "--repo=o/r", "hook", "PreToolUse"],
            '{"conversationId": "abc", "tool": "run_command"}',
        )
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(out), {"decision": "allow"})
        self.assertEqual(err, "")

    def test_bare_and_reordered_hook_empty_stdin(self):
        for argv in (
            ["hook", "SubagentStop"],
            ["--repo", "o/r", "--home", "/tmp/h", "hook", "Stop"],
        ):
            rc, out, err = self._run_main(argv, "")
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(out), {})
            self.assertEqual(err, "")

    def test_non_hook_flags_and_extra_args_still_rejected(self):
        for argv in (
            ["--home", "/tmp/h", "board"],
            ["--home"],
            ["--home", "/tmp/h", "hook", "PreToolUse", "extra"],
        ):
            rc, _out, err = self._run_main(argv, "{}")
            self.assertEqual(rc, 2, argv)
            self.assertIn("unknown command", err, argv)

    def test_subprocess_legacy_hook_invocation(self):
        proc = subprocess.run(
            [
                sys.executable,
                str(ROOT / "python" / "sigaba_research.py"),
                "--home",
                "/tmp/h",
                "--repo",
                "o/r",
                "hook",
                "PreToolUse",
            ],
            input='{"tool_name": "exec_command"}\n',
            text=True,
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0)
        self.assertEqual(json.loads(proc.stdout), {})
        self.assertEqual(proc.stderr, "")


if __name__ == "__main__":
    unittest.main()
