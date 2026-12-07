"""CI test suite for Research Protocol v2 (runs without Lean):
- Gate rules R1–R6 (task vs admin, canonical primitive_id/assumption_id matching, H0 & H_eff bounds,
  backup submissions permitted, R3 orphan props, gate.yml wiring)
- Continuous closed loop (P1–P5, attack -> invalidation -> redesign, shared 12h auto-stop)
- Multi-machine coordination (GitHub single source of truth, body+comment lease renewal, stale takeover,
  in-flight invalidation, shared attempt history)
- Clean-index verified snapshot commits in `done` & report archiving on redispatch
- Provider hooks H1–H6 (Claude, Codex, Antigravity): atomic session/provider binding, expired worker
  grace-then-deny, `apply_patch` multi-path & shell write confinement, fail-closed
- Lightweight child goal registration, domain fairness, prefix-cached prompts, `skills diff`
"""

from __future__ import annotations

import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from common import REPO  # noqa: F401
import dag as D
import dag_tools as DT
from research import controller as C
from research import hooks as H
from research import records as R
from research.remote import FakeGitHub


def _git(cwd: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(cwd), *args], check=True, capture_output=True, text=True).stdout


def _make_remote_dag(tmp: Path) -> tuple[Path, Path]:
    bare = tmp / "origin.git"
    bare.mkdir()
    _git(bare, "init", "--bare", "-b", "main")
    work = tmp / "seed"
    _git(tmp, "clone", str(bare), str(work))
    _git(work, "config", "user.email", "test@example.com")
    _git(work, "config", "user.name", "Test")
    for d in ("dag/Definitions", "dag/Solutions", "dag/Notes", "env", "meta"):
        (work / d).mkdir(parents=True, exist_ok=True)
    (work / "env" / "environments.json").write_text(json.dumps({
        "environments": [{"id": "env-1", "state": "default", "std": None}]
    }))
    (work / "meta" / "trusted.json").write_text(json.dumps({
        "mode": "open", "accept": ["alice", "bob"], "automerge": ["alice", "bob"],
        "maintainers": ["alice"]
    }))
    (work / "dag" / "Definitions" / "Def_Prim.lean").write_text("def Prim.P : Nat := 1\n")
    (work / "dag" / "Definitions" / "Def_Prim.json").write_text(json.dumps({
        "name": "Prim", "title": "Toy primitive", "tags": ["primitive"]
    }))
    (work / "dag" / "Definitions" / "Def_ToyA.lean").write_text("def ToyA.A : Nat := 1\n")
    (work / "dag" / "Definitions" / "Def_ToyA.json").write_text(json.dumps({
        "name": "ToyA", "title": "Toy assumption", "tags": ["assumption"]
    }))
    goal = {
        "schema": "sigaba.goal.v2",
        "kind": "primitive",
        "title": "Minimize cost of Prim",
        "roots": [],
        "definitions": ["definition:Prim", "definition:ToyA"],
        "objective": {"kind": "minimize_cost", "threshold": None},
        "policy": {"forbidden_routes": [], "intent": "test"},
        "parent": None,
    }
    gpath, gtext = R.goal_note(goal)
    (work / gpath).write_text(gtext)
    _git(work, "add", ".")
    _git(work, "commit", "-m", "initial")
    _git(work, "push", "origin", "HEAD:main")

    rec_wt = tmp / "rec-seed"
    _git(tmp, "clone", str(bare), str(rec_wt))
    _git(rec_wt, "config", "user.email", "test@example.com")
    _git(rec_wt, "config", "user.name", "Test")
    _git(rec_wt, "checkout", "--orphan", "records")
    _git(rec_wt, "rm", "-rf", ".")
    (rec_wt / "env-1.jsonl").write_text("")
    _git(rec_wt, "add", "env-1.jsonl")
    _git(rec_wt, "commit", "-m", "init records")
    _git(rec_wt, "push", "origin", "records")
    return bare, work


def _push_records(bare: Path, tmp: Path, recs: list[dict], tag: str = "") -> None:
    d = tmp / f"rec-push-{len(recs)}-{tag}-{abs(hash(str(recs))) % 10000}"
    _git(tmp, "clone", "-b", "records", str(bare), str(d))
    _git(d, "config", "user.email", "test@example.com")
    _git(d, "config", "user.name", "Test")
    (d / "env-1.jsonl").write_text("".join(json.dumps(r) + "\n" for r in recs))
    _git(d, "add", "env-1.jsonl")
    _git(d, "commit", "-m", "update records")
    _git(d, "push", "origin", "records")


class ResearchV2CITest(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="sigaba-v2-ci-"))
        self.bare, self.seed = _make_remote_dag(self.tmp)
        self.now = 1_700_000_000.0
        self.gh = FakeGitHub("org/dag", login="alice", push=True)

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def _ctl(self, name: str = "a", gh=None, verifier=None) -> C.Controller:
        return C.Controller(
            home=self.tmp / f"home-{name}",
            repo="org/dag",
            gh=gh or self.gh,
            clock=lambda: self.now,
            verifier=verifier or (lambda base, new, recs, out: {"ok": True, "env": "env-1", "items": []}),
            remote_url=lambda repo: str(self.bare),
        )

    def test_gate_r1_to_r5_canonical_prim_and_h0(self):
        """R1–R5: canonical primitive_id matching, H0 bound before first attack, H_eff invalidation,
        backup submission allowed, R3 orphan prop rejected, and gate.yml wiring."""
        dag = D.Dag(self.seed)
        gfp = R.goal_fingerprint({
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Minimize cost of Prim",
            "roots": [], "definitions": ["definition:Prim", "definition:ToyA"],
            "objective": {"kind": "minimize_cost", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": "test"}, "parent": None,
        })
        tid = R.new_uuid()
        desc = {
            "schema": "sigaba.task.v2", "task_id": tid, "goal": gfp,
            "target": "definition:Prim", "target_params": None, "target_bound": None,
            "domain": "design", "title": "Test task", "scope": "Build submission", "related": [],
        }
        fetched = self.tmp / "fetched"
        (fetched / "dag" / "Notes").mkdir(parents=True)
        note_rel = f"dag/Notes/task-{tid[:8]}-test.md"
        (fetched / note_rel).write_text(
            f"---\ntitle: Test\ntags: [research-summary]\nrefs: [definition:Prim]\n---\n\nDone.\n\n"
            f"{R.render_block('summary', {'schema': 'sigaba.summary.v2', 'task_id': tid, 'goal': gfp, 'outcome': 'done', 'pr': 1})}\n"
        )
        rows = [{"filename": note_rel, "status": "added", "type": "blob", "mode": "100644",
                 "size": (fetched / note_rel).stat().st_size}]
        self.assertFalse(DT.precheck(dag, rows, fetched, "bob", branch="manual")["ok"])
        pre_ok = DT.precheck(dag, rows, fetched, "bob", branch=f"research/{tid}",
                             first_commit_msg=f"Init\n\n{R.render_block('task', desc)}")
        self.assertTrue(pre_ok["ok"], pre_ok["problems"])

        # Decide requires `--dag` base when a task descriptor is present.
        dec_no_base = DT.decide(pre_ok, {"ok": True, "env": "env-1", "revision": "a" * 40,
                                         "items": [{"path": note_rel, "kind": "note", "status": "OK"}]},
                                "bob", "pull_request_target", "env-1", "a" * 40, 0, base=None)
        self.assertEqual(dec_no_base["conclusion"], "failure")
        self.assertIn("--dag", dec_no_base["comment"])

        # Canonical primitive_id anchored on Def_Prim.lean.
        prim_id, wrong_prim_id = "9" * 64, "8" * 64
        a_id, p_id = "a" * 64, "b" * 64
        recs = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
        ]}
        env = {"id": "env-1", "std": None}
        # Submission for an unrelated primitive_id is rejected by R2!
        res_wrong_prim = {"items": [
            {"kind": "definition", "path": "dag/Definitions/Def_Wrong.lean", "status": "OK",
             "props": {"Wrong.claim": "3" * 64},
             "claims": [{"prop": "Wrong.claim", "claim_kind": "submission", "primitive_id": wrong_prim_id,
                         "N": "10", "premises": []}]},
        ]}
        probs_wp = DT.gate_research_problems(dag, recs, env, desc, res_wrong_prim)
        self.assertTrue(any("does not match goal's anchored primitive" in p for p in probs_wp), probs_wp)

        # Attack with c >= H0 is rejected even before any prior proven attack exists!
        res_bad_h0 = {"items": [
            {"kind": "definition", "path": "dag/Definitions/Def_AtkH0.lean", "status": "OK",
             "props": {"AtkH0.a": "4" * 64},
             "claims": [{"prop": "AtkH0.a", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "128", "H0": "128"}]},
        ]}
        probs_h0 = DT.gate_research_problems(dag, recs, env, desc, res_bad_h0)
        self.assertTrue(any("H_eff=128" in p for p in probs_h0), probs_h0)

        # Now add a proven attack lowering H_eff to 96; check broken submission, weak attack, and valid backup.
        recs["env-1"] += [
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64,
             "props": {"ToyA.atk96": "2" * 64}, "declared_assumptions": [a_id],
             "claims": [{"prop": "ToyA.atk96", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "96", "H0": "128"}]},
            {"kind": "solution", "path": "dag/Solutions/ToyA_atk96/Sub_1.lean", "name": "ToyA.atk96",
             "env": "env-1", "status": "ACCEPTED", "prop": "ToyA.atk96", "proof_type": "prove", "uses": []},
        ]
        res_broken = {"items": [
            {"kind": "definition", "path": "dag/Definitions/Def_BadSub.lean", "status": "OK",
             "props": {"BadSub.claim": "3" * 64, "BadSub.orphan": "4" * 64},
             "claims": [{"prop": "BadSub.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "100", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "128"}]}]},
        ]}
        probs = DT.gate_research_problems(dag, recs, env, desc, res_broken)
        self.assertTrue(any("H_eff=96" in p for p in probs), probs)
        self.assertTrue(any("R3:" in p and "BadSub.orphan" in p for p in probs), probs)

        res_good = {"items": [
            {"kind": "definition", "path": "dag/Definitions/Def_GoodSub.lean", "status": "OK",
             "props": {"GoodSub.claim": "6" * 64, "GoodSub.helper": "7" * 64, "GoodSub.proved": "8" * 64},
             "referenced_in_module": ["GoodSub.helper"],
             "claims": [{"prop": "GoodSub.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "999999", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "80"}]}]},
            {"kind": "solution", "path": "dag/Solutions/GoodSub_proved/Sub_1.lean", "status": "ACCEPTED",
             "prop": "GoodSub.proved", "proof_type": "prove", "uses": []},
        ]}
        self.assertEqual(DT.gate_research_problems(dag, recs, env, desc, res_good), [])

        # Verify gate.yml wires branch, first commit msg, base, and records.
        gate_yml = (REPO / "templates/dag/.github/workflows/gate.yml").read_text()
        for tok in ("--branch", "--first-commit-msg-file", "--dag base", "--records records"):
            self.assertIn(tok, gate_yml)

    def test_clean_snapshot_commit_and_report_archiving_on_redispatch(self):
        """`done()` commits ONLY exact verified bytes (ignoring pre-staged/unverified worktree edits)
        and archives report.json so redispatch starts with a clean inbox."""
        def fake_ver(base, new, recs, out):
            return {"ok": True, "env": "env-1", "items": [
                {"path": "dag/Notes/clean.md", "kind": "note", "status": "OK"}
            ]}
        ctl = self._ctl("snap", verifier=fake_ver)
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid = d1["task"]
        wt = Path(ctl.st.task(tid)["worktree"])
        # Pre-stage an unrelated file in the worktree index!
        (wt / "dag" / "Notes" / "sneaky.md").write_text("sneaky\n")
        _git(wt, "add", "dag/Notes/sneaky.md")
        # Write the verified file and report (`unresolved` so task returns to `planned`).
        (wt / "dag" / "Notes" / "clean.md").write_text("---\ntitle: Clean\n---\nVerified.\n")
        rep = {
            "outcome": "unresolved", "summary": "Partial progress.",
            "established": [], "attempted": ["a"], "blockers": ["b"],
            "follow_ups": [], "files": ["dag/Notes/clean.md"], "falsification": "skipped",
        }
        (wt / ".sigaba" / "report.json").write_text(json.dumps(rep))
        ctl.done(tid)
        # Committed tree must contain clean.md and NOT sneaky.md!
        committed = _git(wt, "ls-tree", "-r", "--name-only", "HEAD").splitlines()
        self.assertIn("dag/Notes/clean.md", committed)
        self.assertNotIn("dag/Notes/sneaky.md", committed)
        # report.json must be archived and cleared!
        self.assertFalse((wt / ".sigaba" / "report.json").exists())
        self.assertTrue((wt / ".sigaba" / "reports" / f"{d1['dispatch']}.json").exists())

        # Redispatch must succeed and lease renewal comment must extend active_until for peers!
        self.now += 20 * 60
        d2 = ctl.next(minutes=30, provider="claude")
        self.assertEqual(d2["task"], tid)
        ctl_b = self._ctl("peer", gh=self.gh)
        # Advance past d1's original deadline+grace (35m), but still inside d2's renewed lease (55m).
        self.now += 20 * 60
        open_prs = ctl_b._parse_open_task_prs(self.now)
        self.assertEqual(len(open_prs), 1)
        self.assertFalse(open_prs[0]["stale"])

    def test_hooks_expired_binding_atomic_sessions_apply_patch_and_shell_confinement(self):
        """Verify expired dispatch retains binding (grace-only report then deny), multi-session
        atomic claim never cross-binds, apply_patch checks all paths, and shell writes are confined."""
        ctl = self._ctl("hk")
        ctl.sync()
        ctl.st.put("max_parallel", 3)
        d1 = ctl.next(minutes=30, provider="codex")
        d2 = ctl.next(minutes=30, provider="codex")
        did1, did2 = d1["dispatch"], d2["dispatch"]
        wt1 = Path(ctl.st.task(d1["task"])["worktree"])

        # Two concurrent sessions spawn simultaneously -> atomic bind matches each to its own session!
        H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "tool_name": "collaborationspawn_agent",
            "tool_input": {"agent_type": "sigaba-worker", "task_name": did1, "message": "enc1"},
        })
        H.handle_event(ctl, "PreToolUse", {
            "session_id": "s2", "tool_name": "collaborationspawn_agent",
            "tool_input": {"agent_type": "sigaba-worker", "task_name": did2, "message": "enc2"},
        })
        # Session s2 starts first: must bind did2, NOT did1!
        r2 = H.handle_event(ctl, "SubagentStart", {"session_id": "s2", "agent_id": "w_s2", "source": "CODEX"})
        self.assertIn(did2, r2["hookSpecificOutput"]["additionalContext"])
        self.assertEqual(ctl.st.dispatch(did2)["worker_id"], "w_s2")
        self.assertIsNone(ctl.st.dispatch(did1)["worker_id"])
        r1 = H.handle_event(ctl, "SubagentStart", {"session_id": "s1", "agent_id": "w_s1", "source": "CODEX"})
        self.assertIn(did1, r1["hookSpecificOutput"]["additionalContext"])

        # Codex apply_patch: allowed inside wt1, denied if ANY path escapes wt1!
        good_patch = f"*** Begin Patch\n*** Add File: {wt1}/dag/Notes/ok.md\n+hi\n*** End Patch\n"
        bad_patch = f"*** Begin Patch\n*** Update File: {wt1}/dag/Notes/ok.md\n*** Add File: /tmp/escape.txt\n+x\n*** End Patch\n"
        self.assertEqual(H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "agent_id": "w_s1", "tool_name": "apply_patch",
            "tool_input": {"patch": good_patch},
        }), {})
        self.assertEqual(H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "agent_id": "w_s1", "tool_name": "apply_patch",
            "tool_input": {"patch": bad_patch},
        })["hookSpecificOutput"]["permissionDecision"], "deny")

        # Shell write outside worktree is denied!
        self.assertEqual(H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "agent_id": "w_s1", "tool_name": "Bash",
            "tool_input": {"command": "echo bad > /tmp/escape.txt"},
        })["hookSpecificOutput"]["permissionDecision"], "deny")

        # Expire ALL dispatches (only expired remain) -> hooks MUST stay active and enforce grace-only!
        ctl.stop()
        # Non-report write is denied during grace!
        self.assertEqual(H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "agent_id": "w_s1", "tool_name": "Write",
            "tool_input": {"file_path": str(wt1 / "dag" / "Notes" / "late.md")},
        })["hookSpecificOutput"]["permissionDecision"], "deny")
        # Writing report.json IS allowed during grace!
        self.assertEqual(H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "agent_id": "w_s1", "tool_name": "Write",
            "tool_input": {"file_path": str(wt1 / ".sigaba" / "report.json")},
        }), {})
        # After grace expires, even report.json is denied!
        self.now += C.DEFAULT_GRACE_SECONDS + 10
        self.assertEqual(H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "agent_id": "w_s1", "tool_name": "Write",
            "tool_input": {"file_path": str(wt1 / ".sigaba" / "report.json")},
        })["hookSpecificOutput"]["permissionDecision"], "deny")

    def test_continuous_loop_shared_stall_and_in_flight_invalidation(self):
        """Full closed loop: P1 -> valid submission -> P5 & P4 keyed on exact premise -> attack lowers
        H_eff -> in-flight dispatch expired + P1 redesign + shared 12h stall timer."""
        (self.seed / "dag" / "Definitions" / "Def_Sub1.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\n"
            "def Sub1.claim : Prop := True\ndef Sub1.leaf : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_Sub1.json").write_text(json.dumps({
            "name": "Sub1", "title": "First submission"
        }))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add Sub1")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, a_id, p_id = "9" * 64, "a" * 64, "b" * 64
        recs = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub1.lean", "name": "Sub1",
             "env": "env-1", "status": "OK", "id": "2" * 64,
             "props": {"Sub1.claim": "3" * 64, "Sub1.leaf": "4" * 64},
             "claims": [{"prop": "Sub1.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "1000", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub1_claim/Sub_1.lean", "name": "Sub1.claim",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "Sub1.claim", "proof_type": "prove",
             "uses": ["Sub1.leaf"]},
        ]
        _push_records(self.bare, self.tmp, recs, "s1")
        ctl = self._ctl("loop")
        ctl.sync()
        disp = ctl.next(minutes=30, provider="claude")
        self.assertEqual(ctl.st.task(disp["task"])["target"], "prop:Sub1.leaf")
        # Bind worker
        H.handle_event(ctl, "PreToolUse", {
            "session_id": "sl", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": disp["dispatch"], "prompt": "Start."},
        })
        H.handle_event(ctl, "SubagentStart", {"session_id": "sl", "agent_id": "wl_1"})

        # Proven attack at c=96 < 128 -> invalidates Sub1, expires running dispatch, enqueues P1 redesign!
        recs += [
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id],
             "props": {"ToyA.atk96": "5" * 64},
             "claims": [{"prop": "ToyA.atk96", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "96", "H0": "128"}]},
            {"kind": "solution", "path": "dag/Solutions/ToyA_atk96/Sub_1.lean", "name": "ToyA.atk96",
             "env": "env-1", "status": "ACCEPTED", "prop": "ToyA.atk96", "proof_type": "prove",
             "uses": [], "time": C.now_iso(self.now)},
        ]
        _push_records(self.bare, self.tmp, recs, "s2")
        s = ctl.sync()
        self.assertIn(disp["dispatch"], s["expired_dispatches"])
        self.assertTrue(any(t["priority"] == 1 and "Redesign" in t["descriptor"]["title"]
                            for t in ctl.st.tasks("state='planned'")))

        # 12h with no improvement -> stalled!
        self.now += 12 * 3600 + 1
        ctl.st.x("DELETE FROM tasks")
        s2 = ctl.sync()
        self.assertTrue(len(s2["stalled"]) >= 1)

    def test_skills_synced(self):
        self.assertEqual(C.skills_diff(), [])


if __name__ == "__main__":
    unittest.main()
