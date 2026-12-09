"""Tests for the unhobbled harness prototypes (sigaba_board, sigaba_automerge, v2 templates)."""

from __future__ import annotations

import json
import sys
import tempfile
import threading
import time
import unittest
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

import sigaba_automerge as AM  # noqa: E402
import sigaba_board as B  # noqa: E402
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
        self.assertIn("SigabaNeo.Spec (P) (R) (u)", s1)
        self.assertIn("(u).Valid (SigabaNeo.Registry.initial (as))", s1)

        da, sa = ST.generate_attack(["Definitions.Def_A"], "A", "shape0", "SigabaNeo.Growth.poly 2")
        self.assertTrue(da.startswith("Target_Attack_"))
        self.assertIn("(A).Attack (shape0) ((SigabaNeo.Growth.poly 2) : SigabaNeo.Growth)", sa)

        dr, sr = ST.generate_refute_premise(["Definitions.Def_A"], "A", "shape0", "SigabaNeo.Growth.exp 1")
        self.assertTrue(dr.startswith("Target_Refute_"))
        self.assertIn("¬ (A).HardAt (shape0) ((SigabaNeo.Growth.exp 1) : SigabaNeo.Growth)", sr)

        bc = ST.generate_bind_check(["Definitions.Def_T"], da, ST.attack_expr("A", "shape0", "SigabaNeo.Growth.poly 2"), "SigabaNeo.Trusted.Assumption")
        self.assertIn(f"example : ({da} : Prop) =", bc)
        self.assertIn(":= rfl", bc)

        # Verify per-target binding through the real dag_verify.check_item entry point:
        # helper lemmas are unaffected, while registered final targets enforce Lean `rfl` binding.
        import dag_verify as DV
        import dag as D
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "dag" / "Definitions").mkdir(parents=True)
            (root / "dag" / "Solutions" / "FinalTarget").mkdir(parents=True)
            (root / "dag" / "Solutions" / "HelperLemma").mkdir(parents=True)
            (root / "dag" / "Definitions" / "Def_T.lean").write_text("def FinalTarget : Prop := True\n")

            class StubWS:
                def __init__(self, bind_rc: int):
                    self.dir = root
                    self.bind_rc = bind_rc
                def outputs(self):
                    return {}
                def lint(self, path, imports):
                    return {"status": "OK", "problems": []}
                def build(self, mods):
                    class B:
                        returncode = 0
                        stdout = ""
                        stderr = ""
                    return B()
                def platform(self, cmd):
                    return {"status": "OK", "uses": []}
                def run(self, cmd):
                    class R:
                        def __init__(self, c):
                            self.returncode = c
                            self.stderr = "type mismatch" if c else ""
                            self.stdout = ""
                    return R(self.bind_rc)

            dag = D.Dag(root)
            spec_map = {
                "FinalTarget": {
                    "kind": "attack",
                    "assumption": "A",
                    "shape": "shape0",
                    "growth": "SigabaNeo.Growth.poly 2",
                }
            }

            def sol_item(prop_name: str):
                p = f"dag/Solutions/{prop_name}/Sub_1.lean"
                txt = f"import Definitions.Def_T\ntheorem solution : {prop_name} := trivial\n"
                (root / p).write_text(txt)
                return {
                    "path": p,
                    "kind": "solution",
                    "text": txt,
                    "meta": {"prop": prop_name, "proof_type": "prove"},
                    "match": D.classify(p)[1],
                    "imports": ["Definitions.Def_T"],
                }

            # 1. Helper lemma not in expected_targets passes even when bind_rc=1.
            r_helper = DV.check_item(
                sol_item("HelperLemma"), StubWS(bind_rc=1), dag, root, set(), {}, {}, set(), {}, ROOT,
                expected_targets=spec_map,
            )
            self.assertEqual(r_helper["status"], "ACCEPTED")

            # 2. Registered final target with mismatching Prop is rejected with WA.
            r_bad = DV.check_item(
                sol_item("FinalTarget"), StubWS(bind_rc=1), dag, root, set(), {}, {}, set(), {}, ROOT,
                expected_targets=spec_map,
            )
            self.assertEqual(r_bad["status"], "WA")
            self.assertIn("does not match", r_bad["message"])

            # 3. Registered final target with matching Prop is ACCEPTED.
            r_ok = DV.check_item(
                sol_item("FinalTarget"), StubWS(bind_rc=0), dag, root, set(), {}, {}, set(), {}, ROOT,
                expected_targets=spec_map,
            )
            self.assertEqual(r_ok["status"], "ACCEPTED")

            # Verify Dag.std_release resolves core manifest even without env/std.json or std tag.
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


if __name__ == "__main__":
    unittest.main()
