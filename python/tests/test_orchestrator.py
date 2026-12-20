"""Unit and end-to-end tests for sigaba_orchestrator (separate orchestrator + revive loop)."""

from __future__ import annotations

import json
import stat
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

import sigaba_board as B  # noqa: E402
import sigaba_orchestrator as O  # noqa: E402


def _make_fake_cli(script_path: Path, body: str) -> Path:
    script_path.write_text("#!/usr/bin/env python3\n" + body)
    script_path.chmod(script_path.stat().st_mode | stat.S_IXUSR)
    return script_path


class TestProviderAdapters(unittest.TestCase):
    def test_normalize_and_detect_provider(self):
        self.assertEqual(O.normalize_provider("claude"), "claude")
        self.assertEqual(O.normalize_provider("claude-code"), "claude")
        self.assertEqual(O.normalize_provider("codex"), "codex")
        self.assertEqual(O.normalize_provider("agy"), "antigravity")
        self.assertEqual(O.normalize_provider("Antigravity"), "antigravity")
        with self.assertRaises(ValueError):
            O.normalize_provider("unknown-cli")

        # Active session markers win over persistent config env vars (CODEX_HOME, CLAUDE_CODE_DISABLE_*).
        self.assertEqual(
            O.detect_provider(
                None,
                env={"CODEX_THREAD_ID": "t1", "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1"},
            ),
            "codex",
        )
        self.assertEqual(
            O.detect_provider(
                None,
                env={"AGY_CONVERSATION_ID": "c1", "CODEX_HOME": "/home/example/.codex"},
            ),
            "antigravity",
        )
        self.assertEqual(O.detect_provider(None, env={"CLAUDECODE": "1"}), "claude")
        self.assertEqual(O.detect_provider("agy", env={"CLAUDECODE": "1"}), "antigravity")

        # Ambiguous active markers must fail explicitly rather than guessing.
        with self.assertRaises(RuntimeError):
            O.detect_provider(None, env={"CLAUDECODE": "1", "CODEX_THREAD_ID": "t1"})

    def test_claude_command_build_and_parse(self):
        dag = Path("/tmp/dag")
        argv, stdin, pre_sid = O.build_provider_command(
            "claude",
            "initial prompt",
            dag_dir=dag,
            model="opus",
            extra_args=["--effort", "high"],
        )
        self.assertEqual(argv[:4], ["claude", "-p", "--output-format", "json"])
        self.assertIn("--session-id", argv)
        self.assertIsNotNone(pre_sid)
        self.assertIn("--permission-mode", argv)
        self.assertIn("auto", argv)
        self.assertIn("--model", argv)
        self.assertIn("opus", argv)
        self.assertEqual(stdin, "initial prompt")

        argv2, stdin2, pre_sid2 = O.build_provider_command(
            "claude",
            "resume prompt",
            dag_dir=dag,
            session_id="sess-123",
            unsafe_auto_approve=True,
        )
        self.assertIn("--resume", argv2)
        self.assertIn("sess-123", argv2)
        self.assertNotIn("--session-id", argv2)
        self.assertIn("--dangerously-skip-permissions", argv2)
        self.assertIsNone(pre_sid2)
        self.assertEqual(stdin2, "resume prompt")

        parsed = O.parse_provider_output(
            "claude",
            json.dumps({"session_id": "sess-123", "result": "Dispatched Design and Crypto."}),
            "",
        )
        self.assertEqual(parsed["session_id"], "sess-123")
        self.assertIn("Dispatched Design", parsed["summary"])
        self.assertFalse(parsed["session_reset"])

        # Missing conversation stderr triggers session_reset.
        parsed_missing = O.parse_provider_output(
            "claude",
            "",
            "No conversation found with session ID: 123",
            fallback_session_id="123",
        )
        self.assertTrue(parsed_missing["session_reset"])

    def test_codex_command_build_and_parse(self):
        dag = Path("/tmp/dag")
        with tempfile.TemporaryDirectory() as td:
            last_msg = Path(td) / "last.txt"
            argv, stdin, _ = O.build_provider_command(
                "codex",
                "go",
                dag_dir=dag,
                model="gpt-6.3-astra",
                last_msg_file=last_msg,
            )
            self.assertEqual(argv[:3], ["codex", "exec", "--json"])
            self.assertIn("--approve-for-me", argv)
            self.assertEqual(argv[-1], "-")
            self.assertEqual(stdin, "go")

            argv2, stdin2, _ = O.build_provider_command(
                "codex",
                "continue",
                dag_dir=dag,
                session_id="thr-999",
                unsafe_auto_approve=True,
                last_msg_file=last_msg,
            )
            self.assertEqual(argv2[:4], ["codex", "exec", "resume", "--json"])
            self.assertNotIn("--approve-for-me", argv2)
            self.assertIn("--dangerously-bypass-approvals-and-sandbox", argv2)
            self.assertEqual(argv2[-2:], ["thr-999", "-"])
            self.assertEqual(stdin2, "continue")

            last_msg.write_text("Opened Draft PR #7 and updated crypto worker.")
            jsonl = "\n".join(
                [
                    json.dumps({"type": "thread.started", "thread_id": "thr-999"}),
                    json.dumps({"type": "turn.completed"}),
                ]
            )
            parsed = O.parse_provider_output("codex", jsonl, "", last_msg_file=last_msg)
            self.assertEqual(parsed["session_id"], "thr-999")
            self.assertIn("Draft PR #7", parsed["summary"])

    def test_antigravity_command_build_parse_and_utf8_byte_limit(self):
        dag = Path("/tmp/dag")
        argv, stdin, _ = O.build_provider_command(
            "antigravity",
            "hello agy",
            dag_dir=dag,
            model="gemini-pro",
        )
        self.assertEqual(argv[:3], ["agy", "--output-format", "json"])
        self.assertIn("--mode", argv)
        self.assertIn("auto", argv)
        self.assertIn("--print=hello agy", argv)
        self.assertIsNone(stdin)

        # Multi-byte UTF-8 prompt (50,000 Japanese chars = 150,000 bytes) must stay <= 60,000 bytes.
        huge_utf8 = "暗" * 50_000
        argv_big, _, _ = O.build_provider_command("antigravity", huge_utf8, dag_dir=dag)
        print_arg = [a for a in argv_big if a.startswith("--print=")][0]
        payload = print_arg[len("--print=") :]
        self.assertLessEqual(len(payload.encode("utf-8")), 60_000)
        self.assertTrue(payload.endswith("...[truncated]"))

        argv2, _, _ = O.build_provider_command(
            "antigravity",
            "next cycle",
            dag_dir=dag,
            session_id="conv-abc",
            unsafe_auto_approve=True,
        )
        self.assertIn("--resume", argv2)
        self.assertIn("conv-abc", argv2)
        self.assertIn("--dangerously-skip-permissions", argv2)
        self.assertIn("--print=next cycle", argv2)

        parsed = O.parse_provider_output(
            "antigravity",
            json.dumps({"conversation_id": "conv-abc", "response": "Both tracks active."}),
            "",
        )
        self.assertEqual(parsed["session_id"], "conv-abc")
        self.assertEqual(parsed["summary"], "Both tracks active.")


class TestStateIsolationAndLocking(unittest.TestCase):
    def test_per_dag_state_dir_isolation(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            dag_a = root / "dag_a"
            dag_b = root / "dag_b"
            dag_a.mkdir()
            dag_b.mkdir()
            s_a = B.resolve_state_dir(dag_a)
            s_b = B.resolve_state_dir(dag_b)
            self.assertNotEqual(s_a, s_b)
            self.assertEqual(s_a, O.resolve_state_dir(dag_a))
            # Explicit --state-dir overrides per-DAG default.
            custom = root / "custom_state"
            self.assertEqual(O.resolve_state_dir(dag_a, custom), custom.resolve())


class TestSupervisorLoopEndToEnd(unittest.TestCase):
    def test_revive_resume_goal_steering_retry_and_handoff_rotation(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            dag_dir = root / "dag_repo"
            (dag_dir / "dag" / "Notes").mkdir(parents=True)
            state_dir = root / "state"
            calls_log = root / "calls.jsonl"

            # Turn 1: succeeds, queues steering.
            # Turn 2: fails (exit 1) -> steering MUST be preserved!
            # Turn 3: succeeds -> receives preserved steering, writes handoff.md!
            # Turn 4: rotates cleanly to a fresh session because orchestrator wrote handoff.md!
            # Note: turns 1..3 make no forced idle reset even without board changes.
            fake_cli = _make_fake_cli(
                root / "fake_claude.py",
                f"""
import json, sys
from pathlib import Path

calls_log = Path({str(calls_log)!r})
state_dir = Path({str(state_dir)!r})
argv = sys.argv[1:]
prompt = sys.stdin.read()

sid = None
for i, a in enumerate(argv):
    if a in ("--session-id", "--resume") and i + 1 < len(argv):
        sid = argv[i + 1]

call_idx = len(calls_log.read_text().splitlines()) + 1 if calls_log.exists() else 1
with calls_log.open("a") as f:
    f.write(json.dumps({{"call": call_idx, "argv": argv, "sid": sid, "prompt": prompt}}) + "\\n")

if call_idx == 1:
    with (state_dir / "inbox.jsonl").open("a") as inf:
        inf.write(json.dumps({{"id": "s1", "ts": "2026-12-21T00:00:00Z", "message": "Prioritize degree reduction"}}) + "\\n")
    print(json.dumps({{"session_id": sid, "result": "Cycle 1 ok"}}))
    sys.exit(0)
if call_idx == 2:
    print("transient failure", file=sys.stderr)
    sys.exit(1)
if call_idx == 3:
    (state_dir / "handoff.md").write_text("Next session: follow up on ExpLUT v3.")
    print(json.dumps({{"session_id": sid, "result": "Cycle 3 ok and wrote handoff"}}))
    sys.exit(0)
print(json.dumps({{"session_id": sid, "result": "Cycle 4 fresh session"}}))
""",
            )

            rc = O.run_supervisor_loop(
                dag_dir=dag_dir,
                repo=None,
                provider="claude",
                state_dir=state_dir,
                goal="Minimize PE_BranchingProgram cost below N=20",
                binary=str(fake_cli),
                cooldown=0.01,
                base_backoff=0.01,
                max_iterations=4,
                include_gh=False,
            )
            self.assertEqual(rc, 0)

            calls = [json.loads(line) for line in calls_log.read_text().splitlines()]
            self.assertEqual(len(calls), 4)

            # Call 1 starts fresh session and includes the human goal.
            self.assertIn("--session-id", calls[0]["argv"])
            sid1 = calls[0]["sid"]
            self.assertIn("Minimize PE_BranchingProgram cost below N=20", calls[0]["prompt"])

            # Call 2 resumes sid1 with steering, then fails (exit 1).
            self.assertIn("--resume", calls[1]["argv"])
            self.assertEqual(calls[1]["sid"], sid1)
            self.assertIn("Prioritize degree reduction", calls[1]["prompt"])

            # Call 3 resumes sid1 and STILL receives the preserved steering directive!
            self.assertIn("--resume", calls[2]["argv"])
            self.assertEqual(calls[2]["sid"], sid1)
            self.assertIn("Prioritize degree reduction", calls[2]["prompt"])

            # Call 4 rotates ONLY because orchestrator wrote handoff.md, and preserves both goal & handoff!
            self.assertIn("--session-id", calls[3]["argv"])
            self.assertNotEqual(calls[3]["sid"], sid1)
            self.assertIn("Minimize PE_BranchingProgram cost below N=20", calls[3]["prompt"])
            self.assertIn("Next session: follow up on ExpLUT v3.", calls[3]["prompt"])

            # Board displays orchestrator status and goal cleanly.
            board = B.compute_board(dag_dir=dag_dir, state_dir=state_dir, include_gh=False)
            self.assertIsNotNone(board["orchestrator"])
            self.assertEqual(board["orchestrator"]["iteration"], 4)
            self.assertIn("Minimize PE_BranchingProgram", board["orchestrator"]["goal"])
            md = B.render_markdown(board)
            self.assertIn("## 7. Dedicated Orchestrator", md)

    def test_timeout_kills_descendant_process_group_promptly(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            dag_dir = root / "dag_repo"
            (dag_dir / "dag").mkdir(parents=True)
            state_dir = root / "state"
            fake_cli = root / "slow_descendant.sh"
            fake_cli.write_text("#!/bin/sh\nsleep 3 &\nwait\n")
            fake_cli.chmod(0o700)

            t0 = time.monotonic()
            rc = O.run_supervisor_loop(
                dag_dir=dag_dir,
                repo=None,
                provider="codex",
                state_dir=state_dir,
                binary=str(fake_cli),
                turn_timeout=0.1,
                max_iterations=1,
                base_backoff=0.0,
                cooldown=0.0,
                include_gh=False,
            )
            elapsed = time.monotonic() - t0
            self.assertEqual(rc, 0)
            # Must terminate process group promptly rather than waiting 3s for the child sleep!
            self.assertLess(elapsed, 1.5)
            st = O.read_orchestrator_status(state_dir)
            self.assertIn("timed out", st["last_error"])

    def test_unexpected_exception_records_crashed_status(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            dag_dir = root / "dag_repo"
            (dag_dir / "dag").mkdir(parents=True)
            (dag_dir / "meta").mkdir(parents=True)
            (dag_dir / "meta" / "config.json").write_text("{broken json")
            state_dir = root / "state"

            with self.assertRaises(json.JSONDecodeError):
                O.run_supervisor_loop(
                    dag_dir=dag_dir,
                    repo=None,
                    provider="codex",
                    state_dir=state_dir,
                    binary="/bin/true",
                    max_iterations=1,
                    include_gh=False,
                )
            st = O.read_orchestrator_status(state_dir)
            self.assertEqual(st["status"], "crashed")
            self.assertIn("JSONDecodeError", st["last_error"])

    def test_detached_start_forwards_leading_dash_provider_args_and_locks(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            dag_dir = root / "dag_repo"
            (dag_dir / "dag").mkdir(parents=True)
            state_dir = root / "state"
            argv_log = root / "argv.json"
            fake_codex = _make_fake_cli(
                root / "fake_codex.py",
                f"""
import json, sys, time
from pathlib import Path
_ = sys.stdin.read()
Path({str(argv_log)!r}).write_text(json.dumps(sys.argv[1:]))
time.sleep(0.05)
print(json.dumps({{"type": "thread.started", "thread_id": "thr-bg-1"}}))
print(json.dumps({{"type": "item.completed", "item": {{"type": "agent_message", "text": "bg cycle ok"}}}}))
""",
            )
            rc = O.main(
                [
                    "start",
                    "--dag",
                    str(dag_dir),
                    "--provider",
                    "codex",
                    "--binary",
                    str(fake_codex),
                    "--state-dir",
                    str(state_dir),
                    "--provider-arg=--skip-git-repo-check",
                    "--cooldown",
                    "0.05",
                    "--no-gh",
                ]
            )
            self.assertEqual(rc, 0)

            try:
                for _ in range(60):
                    st = O.read_orchestrator_status(state_dir)
                    if st and st.get("alive") and st.get("iteration", 0) >= 1 and st.get("session_id") == "thr-bg-1":
                        break
                    time.sleep(0.05)
                else:
                    self.fail(f"detached orchestrator did not progress: {O.read_orchestrator_status(state_dir)}")

                # Leading-dash provider arg was forwarded cleanly!
                forwarded = json.loads(argv_log.read_text())
                self.assertIn("--skip-git-repo-check", forwarded)

                # Starting a second instance while lock is held must fail cleanly.
                rc_dup = O.main(
                    [
                        "start",
                        "--dag",
                        str(dag_dir),
                        "--provider",
                        "codex",
                        "--binary",
                        str(fake_codex),
                        "--state-dir",
                        str(state_dir),
                        "--no-gh",
                    ]
                )
                self.assertEqual(rc_dup, 1)
            finally:
                rc_stop = O.main(["stop", "--state-dir", str(state_dir), "--timeout", "5"])
                self.assertEqual(rc_stop, 0)

            final_st = O.read_orchestrator_status(state_dir)
            self.assertIsNotNone(final_st)
            self.assertFalse(final_st["alive"])
            self.assertEqual(final_st["status"], "stopped")

    def test_pause_resume_stop_and_worker_update_cli(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            dag_dir = root / "dag_repo"
            (dag_dir / "dag").mkdir(parents=True)
            state_dir = root / "state"

            rc = O.main(
                [
                    "worker-update",
                    "--state-dir",
                    str(state_dir),
                    "--slot",
                    "crypto-1",
                    "--role",
                    "cryptanalysis",
                    "--status",
                    "running",
                    "--branch",
                    "crypto/test",
                    "--note",
                    "Running dual attack",
                ]
            )
            self.assertEqual(rc, 0)
            wdata = json.loads((state_dir / "workers" / "crypto-1.json").read_text())
            self.assertEqual(wdata["role"], "cryptanalysis")
            self.assertEqual(wdata["iteration"], 1)

            self.assertEqual(O.main(["steer", "Check LWE-128", "--state-dir", str(state_dir)]), 0)
            unread, n = O.read_unread_steering(state_dir)
            self.assertEqual(n, 1)
            self.assertEqual(unread[0]["message"], "Check LWE-128")

            fake_agy = _make_fake_cli(
                root / "fake_agy.py",
                """
import json, time
time.sleep(0.05)
print(json.dumps({"conversation_id": "conv-1", "response": "tick"}))
""",
            )
            th = threading.Thread(
                target=O.run_supervisor_loop,
                kwargs={
                    "dag_dir": dag_dir,
                    "repo": None,
                    "provider": "antigravity",
                    "state_dir": state_dir,
                    "binary": str(fake_agy),
                    "cooldown": 0.05,
                    "include_gh": False,
                },
                daemon=True,
            )
            th.start()

            for _ in range(40):
                st = O.read_orchestrator_status(state_dir)
                if st and st.get("iteration", 0) >= 1:
                    break
                time.sleep(0.05)
            else:
                self.fail("orchestrator did not complete first iteration")

            O.main(["pause", "--state-dir", str(state_dir)])
            for _ in range(40):
                st = O.read_orchestrator_status(state_dir)
                if st and st.get("status") == "paused":
                    break
                time.sleep(0.05)
            else:
                self.fail("orchestrator did not enter paused state")

            O.main(["resume", "--state-dir", str(state_dir)])
            time.sleep(0.1)
            O._cmd_control(state_dir, action="stop")
            th.join(timeout=5.0)
            self.assertFalse(th.is_alive())
            final_st = O.read_orchestrator_status(state_dir)
            self.assertEqual(final_st["status"], "stopped")


if __name__ == "__main__":
    unittest.main()
