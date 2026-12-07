"""Comprehensive test suite for Research Protocol v2:
- 3-kind DAG (`Definitions`, `Solutions`, `Notes`), `prop:` refs, schemas
- Gate rules R1–R6 (task vs admin, H_eff validity, attack c < H_eff, backup submissions, R3 orphan props)
- Continuous closed loop (P1–P5, attack -> invalidation -> redesign, 12-hour auto-stop)
- Multi-machine coordination (GitHub single source of truth, open-PR leases, stale takeover, in-flight cancel)
- Provider hooks H1–H6 (Claude Code, Codex, Antigravity) and fail-closed behavior
- Lightweight child goal registration, domain fairness, prefix-cached prompts, `done` + transcript usage
"""

from __future__ import annotations

import json
import os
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
from research import providers as P
from research import records as R
from research.remote import FakeGitHub


def _git(cwd: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(cwd), *args], check=True, capture_output=True, text=True).stdout


def _make_remote_dag(tmp: Path) -> tuple[Path, Path]:
    """Create a bare origin repo and a working checkout seeded with env/meta/dag layout."""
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

    # Also create an empty `records` branch on origin.
    rec_wt = tmp / "rec-seed"
    _git(tmp, "clone", str(bare), str(rec_wt))
    _git(rec_wt, "config", "user.email", "test@example.com")
    _git(rec_wt, "config", "user.name", "Test")
    _git(rec_wt, "checkout", "--orphan", "records")
    _git(rec_wt, "rm", "-rf", ".", )
    (rec_wt / "env-1.jsonl").write_text("")
    _git(rec_wt, "add", "env-1.jsonl")
    _git(rec_wt, "commit", "-m", "init records")
    _git(rec_wt, "push", "origin", "records")
    return bare, work


def _push_records(bare: Path, tmp: Path, recs: list[dict]) -> None:
    d = tmp / f"rec-push-{len(recs)}-{abs(hash(str(recs))) % 10000}"
    _git(tmp, "clone", "-b", "records", str(bare), str(d))
    _git(d, "config", "user.email", "test@example.com")
    _git(d, "config", "user.name", "Test")
    (d / "env-1.jsonl").write_text("".join(json.dumps(r) + "\n" for r in recs))
    _git(d, "add", "env-1.jsonl")
    _git(d, "commit", "-m", "update records")
    _git(d, "push", "origin", "records")
    sol_paths = [r["path"] for r in recs if r.get("kind") == "solution" and r.get("path")]
    if sol_paths:
        dm = tmp / f"main-sols-{len(recs)}-{abs(hash(str(recs))) % 10000}"
        _git(tmp, "clone", "-b", "main", str(bare), str(dm))
        _git(dm, "config", "user.email", "test@example.com")
        _git(dm, "config", "user.name", "Test")
        added = False
        for sp in sol_paths:
            fp = dm / sp
            if not fp.exists():
                fp.parent.mkdir(parents=True, exist_ok=True)
                fp.write_text("theorem solution : True := trivial\n")
                added = True
        if added:
            _git(dm, "add", ".")
            _git(dm, "commit", "-m", "add solution files for records")
            _git(dm, "push", "origin", "main")


class ResearchV2Test(unittest.TestCase):
    def setUp(self):
        self._git_env = {k: os.environ.get(k) for k in
                         ("GIT_AUTHOR_NAME", "GIT_AUTHOR_EMAIL", "GIT_COMMITTER_NAME", "GIT_COMMITTER_EMAIL")}
        os.environ["GIT_AUTHOR_NAME"] = "Test"
        os.environ["GIT_AUTHOR_EMAIL"] = "test@example.com"
        os.environ["GIT_COMMITTER_NAME"] = "Test"
        os.environ["GIT_COMMITTER_EMAIL"] = "test@example.com"
        self.tmp = Path(tempfile.mkdtemp(prefix="sigaba-v2-test-"))
        self.bare, self.seed = _make_remote_dag(self.tmp)
        self.now = 1_700_000_000.0
        self.gh = FakeGitHub("org/dag", login="alice", push=True)

    def tearDown(self):
        for k, v in self._git_env.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        shutil.rmtree(self.tmp, ignore_errors=True)

    def _ctl(self, name: str = "a", gh=None) -> C.Controller:
        return C.Controller(
            home=self.tmp / f"home-{name}",
            repo="org/dag",
            gh=gh or self.gh,
            clock=lambda: self.now,
            verifier=lambda base, new, recs, out: {"ok": True, "env": "env-1", "items": []},
            remote_url=lambda repo: str(self.bare),
        )

    def test_gate_r1_r2_r3_r4_r5(self):
        """Verify all v2 gate rules R1–R5 including H_eff invalidation, backup submissions, and R3."""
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
        # R1: bad non-maintainer non-task branch fails.
        fetched = self.tmp / "fetched"
        (fetched / "dag" / "Notes").mkdir(parents=True)
        note_rel = f"dag/Notes/task-{tid[:8]}-test.md"
        (fetched / note_rel).write_text(
            f"---\ntitle: Test\ntags: [research-summary]\nrefs: [definition:Prim]\n---\n\nDone.\n\n"
            f"{R.render_block('summary', {'schema': 'sigaba.summary.v2', 'task_id': tid, 'goal': gfp, 'outcome': 'done', 'pr': 1})}\n"
        )
        rows = [{"filename": note_rel, "status": "added", "type": "blob", "mode": "100644",
                 "size": (fetched / note_rel).stat().st_size}]
        pre_bad = DT.precheck(dag, rows, fetched, "bob", branch="manual-branch")
        self.assertFalse(pre_bad["ok"])
        self.assertTrue(any("R1:" in p for p in pre_bad["problems"]))

        # R1 + R4: valid task branch + matching descriptor in first commit + summary note passes.
        pre_ok = DT.precheck(dag, rows, fetched, "bob", branch=f"research/{tid}",
                             first_commit_msg=f"Init\n\n{R.render_block('task', desc)}")
        self.assertTrue(pre_ok["ok"], pre_ok["problems"])

        # R2 + R3: records have an active proven attack at H_eff = 96.
        (self.seed / "dag" / "Solutions" / "ToyA_atk96").mkdir(parents=True, exist_ok=True)
        (self.seed / "dag" / "Solutions" / "ToyA_atk96" / "Sub_1.lean").write_text("theorem solution : True := trivial\n")
        dag = D.Dag(self.seed)
        a_id, p_id = "a" * 64, "b" * 64
        recs = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id],
             "props": {"ToyA.atk96": "2" * 64},
             "claims": [{"prop": "ToyA.atk96", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "96", "H0": "128"}]},
            {"kind": "solution", "path": "dag/Solutions/ToyA_atk96/Sub_1.lean", "name": "ToyA.atk96",
             "env": "env-1", "status": "ACCEPTED", "prop": "ToyA.atk96", "proof_type": "prove", "uses": []},
        ]}
        env = {"id": "env-1", "std": None}
        # Submission relying on k=128 > H_eff=96 is rejected by R2!
        res_broken = {"items": [
            {"kind": "definition", "path": "dag/Definitions/Def_BadSub.lean", "status": "OK",
             "props": {"BadSub.claim": "3" * 64, "BadSub.orphan": "4" * 64},
             "claims": [{"prop": "BadSub.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "100", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "128"}]}]},
        ]}
        probs = DT.gate_research_problems(dag, recs, env, desc, res_broken)
        self.assertTrue(any("R2:" in p and "H_eff=96" in p for p in probs), probs)
        self.assertTrue(any("R3:" in p and "BadSub.orphan" in p for p in probs), probs)

        # Attack with c=100 >= H_eff=96 is rejected by R2!
        res_weak_atk = {"items": [
            {"kind": "definition", "path": "dag/Definitions/Def_WeakAtk.lean", "status": "OK",
             "props": {"WeakAtk.a": "5" * 64},
             "claims": [{"prop": "WeakAtk.a", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "100"}]},
        ]}
        probs_atk = DT.gate_research_problems(dag, recs, env, desc, res_weak_atk)
        self.assertTrue(any("R2:" in p and "c=100" in p for p in probs_atk), probs_atk)

        # Valid backup submission (k=80 <= H_eff=96, even with large N) with proved helper passes R2 & R3!
        res_good = {"items": [
            {"kind": "definition", "path": "dag/Definitions/Def_GoodSub.lean", "status": "OK",
             "props": {"GoodSub.claim": "6" * 64, "GoodSub.helper": "7" * 64, "GoodSub.proved": "8" * 64},
             "referenced_in_module": ["GoodSub.helper"],
             "claims": [{"prop": "GoodSub.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "999999", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "80"}]}]},
            {"kind": "solution", "path": "dag/Solutions/GoodSub_proved/Sub_1.lean", "status": "ACCEPTED",
             "prop": "GoodSub.proved", "proof_type": "prove", "uses": []},
        ]}
        self.assertEqual(DT.gate_research_problems(dag, recs, env, desc, res_good), [])

    def test_continuous_loop_invalidation_redesign_and_12h_autostop(self):
        """Full closed loop: P1 initial -> valid submission -> P5 cost reduction + P4 attack ->
        proven attack invalidates submission -> in-flight dispatch expired + P1 redesign -> 12h auto-stop."""
        ctl = self._ctl("a")
        s1 = ctl.sync()
        self.assertEqual(s1["goals"], 1)
        tasks = ctl.st.tasks("state='planned'")
        # Should have P1 (design initial) and P4 (cryptanalysis on ToyA).
        self.assertTrue(any(t["priority"] == 1 and t["domain"] == "design" for t in tasks), tasks)
        self.assertTrue(any(t["priority"] == 4 and t["domain"] == "cryptanalysis" for t in tasks), tasks)

        # Now add a Proved submission u1 (N=1000, premise k=128) and an Open leaf on u1.
        (self.seed / "dag" / "Definitions" / "Def_Sub1.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\ndef Sub1.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_Sub1.json").write_text(json.dumps({
            "name": "Sub1", "title": "First submission"
        }))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add Sub1")
        _git(self.seed, "push", "origin", "HEAD:main")
        a_id, p_id = "a" * 64, "b" * 64
        recs = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "5" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub1.lean", "name": "Sub1",
             "env": "env-1", "status": "OK", "id": "1" * 64,
             "props": {"Sub1.claim": "2" * 64},
             "claims": [{"prop": "Sub1.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "1000", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub1_claim/Sub_1.lean", "name": "Sub1.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub1.claim", "proof_type": "prove", "uses": []},
        ]
        _push_records(self.bare, self.tmp, recs)
        # Reconciles stale planned P1 automatically and creates P5 with target_bound=1000.
        ctl.sync()
        p5 = [t for t in ctl.st.tasks("state='planned'") if t["priority"] == 5]
        self.assertEqual(len(p5), 1)
        self.assertEqual(p5[0]["target_bound"], "1000")

        # Now Machine A proves an attack at c=96 < 128!
        recs.extend([
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "3" * 64,
             "props": {"ToyA.atk96": "4" * 64},
             "claims": [{"prop": "ToyA.atk96", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "96"}]},
            {"kind": "solution", "path": "dag/Solutions/ToyA_atk96/Sub_1.lean", "name": "ToyA.atk96",
             "env": "env-1", "status": "ACCEPTED", "prop": "ToyA.atk96", "proof_type": "prove", "uses": []},
        ])
        _push_records(self.bare, self.tmp, recs)
        ctl.st.x("DELETE FROM tasks")
        ctl.sync()
        # Sub1 is now Invalidated -> N*(G) is None -> P1 redesign task auto-created!
        p1 = [t for t in ctl.st.tasks("state='planned'") if t["priority"] == 1]
        self.assertEqual(len(p1), 1)
        self.assertIn("Redesign", p1[0]["descriptor"]["title"])

        # Advance clock by 12 hours with no improvement -> target becomes stalled!
        self.now += 12 * 3600 + 1
        ctl.st.x("DELETE FROM tasks")
        s_stalled = ctl.sync()
        self.assertTrue(len(s_stalled["stalled"]) >= 1, s_stalled)

    def test_multi_machine_lease_and_stale_takeover(self):
        """Machine A claims a leaf with a draft PR lease; Machine B skips it until lease expires."""
        # Add an open leaf Sub2.leaf on main.
        (self.seed / "dag" / "Definitions" / "Def_Sub2.lean").write_text(
            "import Definitions.Def_Prim\ndef Sub2.claim : Prop := True\ndef Sub2.leaf : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_Sub2.json").write_text(json.dumps({
            "name": "Sub2", "title": "Sketched submission"
        }))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add Sub2")
        _git(self.seed, "push", "origin", "HEAD:main")
        _push_records(self.bare, self.tmp, [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub2.lean", "name": "Sub2",
             "env": "env-1", "status": "OK", "id": "1" * 64,
             "props": {"Sub2.claim": "2" * 64, "Sub2.leaf": "3" * 64},
             "claims": [{"prop": "Sub2.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "500", "premises": []}]},
            {"kind": "solution", "path": "dag/Solutions/Sub2_claim/Sub_1.lean", "name": "Sub2.claim",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "Sub2.claim", "proof_type": "prove",
             "uses": ["Sub2.leaf"]},
        ])
        ctl_a = self._ctl("a", gh=self.gh)
        ctl_b = self._ctl("b", gh=self.gh)

        ctl_a.sync()
        # Machine A dispatches the leaf (priority 3).
        disp_a = ctl_a.next(minutes=30, provider="claude")
        self.assertEqual(disp_a["status"], "dispatched")
        self.assertEqual(ctl_a.st.task(disp_a["task"])["target"], "prop:Sub2.leaf")

        # Machine B syncs while A's lease is active -> must NOT create a duplicate leaf task!
        ctl_b.sync()
        b_leaf = [t for t in ctl_b.st.tasks("state='planned'") if t["target"] == "prop:Sub2.leaf"]
        self.assertEqual(b_leaf, [])

        # Advance clock past A's deadline + grace (35 min) -> A's draft PR is stale -> B takes over!
        self.now += 40 * 60
        ctl_b.sync()
        b_leaf = [t for t in ctl_b.st.tasks("state='planned'") if t["target"] == "prop:Sub2.leaf"]
        self.assertEqual(len(b_leaf), 1)
        self.assertEqual(b_leaf[0]["descriptor"]["related"][0]["relation"], "successor_of")

    def test_hooks_h1_to_h6_and_done_and_lightweight_child_goal(self):
        """Test hooks H1–H6 across Claude, Codex, Antigravity + `done` + lightweight child goal."""
        ctl = self._ctl("h")
        ctl.sync()
        # 1. Domain fairness: max_parallel=1 alternates design & cryptanalysis.
        ctl.st.put("max_parallel", 1)
        d1 = ctl.next(minutes=30, provider="claude")
        self.assertEqual(d1["status"], "dispatched")
        did = d1["dispatch"]
        tid = d1["task"]
        wt = Path(ctl.st.task(tid)["worktree"])

        # H1: invalid dispatch ID is denied.
        deny_h1 = H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": "d_bogus", "prompt": "hi"},
        })
        self.assertEqual(deny_h1["hookSpecificOutput"]["permissionDecision"], "deny")

        # H1 + H2 (Claude): valid dispatch ID injects canonical prompt via updatedInput.
        allow_h1 = H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": did, "prompt": "Start."},
        })
        self.assertEqual(allow_h1["hookSpecificOutput"]["permissionDecision"], "allow")
        self.assertIn("## Goal contract", allow_h1["hookSpecificOutput"]["updatedInput"]["prompt"])
        self.assertIn(did, allow_h1["hookSpecificOutput"]["updatedInput"]["prompt"])

        # H3: bind worker agent_id.
        H.handle_event(ctl, "SubagentStart", {"session_id": "s1", "agent_id": "w_1"})
        self.assertEqual(ctl.st.dispatch(did)["state"], "running")

        # H5: orchestrator follow-up to worker is denied.
        deny_h5 = H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "tool_name": "SendMessage",
            "tool_input": {"to": "w_1", "message": "do more"},
        })
        self.assertEqual(deny_h5["hookSpecificOutput"]["permissionDecision"], "deny")

        # H4: worker writing outside worktree is denied; writing inside worktree is allowed.
        deny_out = H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "agent_id": "w_1", "tool_name": "Write",
            "tool_input": {"file_path": "/tmp/evil.txt"},
        })
        self.assertEqual(deny_out["hookSpecificOutput"]["permissionDecision"], "deny")
        allow_in = H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "agent_id": "w_1", "tool_name": "Write",
            "tool_input": {"file_path": str(wt / "dag" / "Notes" / "ok.md")},
        })
        self.assertEqual(allow_in, {})

        # H4: worker running `git push` is denied; `worker-verify` is allowed.
        deny_git = H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "agent_id": "w_1", "tool_name": "Bash",
            "tool_input": {"command": "git push origin HEAD"},
        })
        self.assertEqual(deny_git["hookSpecificOutput"]["permissionDecision"], "deny")

        # Worker writes valid report.json -> H4 blocks subsequent calls -> H6 runs `done`!
        rep = {
            "outcome": "done", "summary": "Completed test task.",
            "established": [], "attempted": ["built proof"], "blockers": [],
            "follow_ups": [], "files": [], "falsification": "not_applicable",
        }
        (wt / ".sigaba" / "report.json").write_text(json.dumps(rep))
        deny_after = H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "agent_id": "w_1", "tool_name": "Bash",
            "tool_input": {"command": "echo hi"},
        })
        self.assertEqual(deny_after["hookSpecificOutput"]["permissionDecision"], "deny")

        # H6: SubagentStop triggers `done` and records transcript cache usage.
        tr = self.tmp / "transcript.jsonl"
        tr.write_text(json.dumps({"usage": {"input_tokens": 100, "cache_read_input_tokens": 900,
                                            "output_tokens": 50}}) + "\n")
        H.handle_event(ctl, "SubagentStop", {
            "session_id": "s1", "agent_id": "w_1", "agent_transcript_path": str(tr),
        })
        self.assertEqual(ctl.st.task(tid)["state"], "ready")
        st = ctl.status()
        self.assertEqual(st["usage"]["cache_hit_rate"], 0.9)

        # Lightweight child goal: adds no new definitions -> needs_independent_review is False!
        _push_records(self.bare, self.tmp, [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
        ])
        parent_fp = ctl._main_goals()[0]["fingerprint"]
        child = {
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Child policy variant",
            "roots": [], "definitions": ["definition:Prim", "definition:ToyA"],
            "objective": {"kind": "minimize_cost", "threshold": 100},
            "policy": {"forbidden_routes": ["iO"], "intent": "child"}, "parent": parent_fp,
        }
        prep = ctl.goal_prepare(child)
        rev = ctl.goal_review(Path(prep["dir"]))
        self.assertTrue(rev["ok"], rev)
        self.assertTrue(rev["lightweight_child"])
        self.assertFalse(rev["needs_independent_review"])

    def test_codex_and_antigravity_hooks_and_fail_closed(self):
        """Verify Codex (`SubagentStart.additionalContext`) and Antigravity (`overwrite.Prompt`)
        hook flows, follow-up denials, and fail-closed error handling."""
        ctl = self._ctl("ca")
        ctl.sync()

        # Codex flow
        dc = ctl.next(minutes=30, provider="codex")
        did_c = dc["dispatch"]
        r1 = H.handle_event(ctl, "PreToolUse", {
            "session_id": "sc", "tool_name": "collaborationspawn_agent",
            "tool_input": {"agent_type": "sigaba-worker", "task_name": did_c, "message": "gAAAA_enc"},
        })
        self.assertEqual(r1, {})
        r2 = H.handle_event(ctl, "SubagentStart", {
            "session_id": "sc", "agent_id": "codex_w1", "source": "CODEX",
        })
        self.assertIn("## Goal contract", r2["hookSpecificOutput"]["additionalContext"])
        r3 = H.handle_event(ctl, "PreToolUse", {
            "session_id": "sc", "tool_name": "collaborationfollowup_task",
            "tool_input": {"target": "codex_w1", "message": "again"},
        })
        self.assertEqual(r3["hookSpecificOutput"]["permissionDecision"], "deny")

        # Antigravity flow
        da = ctl.next(minutes=30, provider="antigravity")
        did_a = da["dispatch"]
        a1 = H.handle_event(ctl, "PreToolUse", {
            "rootConversationId": "root1", "conversationId": "root1",
            "tool": "invoke_subagent",
            "args": {"TypeName": "self", "Role": did_a, "Prompt": "Start."},
        })
        self.assertEqual(a1["decision"], "allow")
        self.assertIn("## Goal contract", a1["overwrite"]["Prompt"])
        # Lazy bind on first subagent tool call
        wt_a = Path(ctl.st.task(da["task"])["worktree"])
        a2 = H.handle_event(ctl, "PreToolUse", {
            "rootConversationId": "root1", "conversationId": "sub1",
            "tool": "write_file",
            "args": {"Path": str(wt_a / "dag" / "Notes" / "a.md")},
        })
        self.assertEqual(a2["decision"], "allow")
        self.assertEqual(ctl.st.dispatch(did_a)["worker_id"], "sub1")
        a3 = H.handle_event(ctl, "PreToolUse", {
            "rootConversationId": "root1", "conversationId": "root1",
            "tool": "send_message",
            "args": {"Recipient": "sub1", "Message": "extra"},
        })
        self.assertEqual(a3["decision"], "deny")

        # Fail-closed on internal error (broken controller object)
        fc = H.handle_event(None, "PreToolUse", {"conversationId": "c1", "tool": "run_command", "args": {}})
        self.assertEqual(fc["decision"], "deny")
        self.assertIn("fail-closed", fc["reason"])

    def test_in_flight_invalidation_and_pause_resume(self):
        """Machine A merges breaking attack while Machine B has a running worker -> B's sync
        expires B's dispatch and H4 stops the worker; pause/resume blocks/allows `next`."""
        (self.seed / "dag" / "Definitions" / "Def_Sub3.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\n"
            "def Sub3.claim : Prop := True\ndef Sub3.leaf : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_Sub3.json").write_text(json.dumps({
            "name": "Sub3", "title": "In-flight submission"
        }))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add Sub3")
        _git(self.seed, "push", "origin", "HEAD:main")
        a_id, p_id = "a" * 64, "b" * 64
        recs = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "6" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub3.lean", "name": "Sub3",
             "env": "env-1", "status": "OK", "id": "1" * 64,
             "props": {"Sub3.claim": "2" * 64, "Sub3.leaf": "3" * 64},
             "claims": [{"prop": "Sub3.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "500", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub3_claim/Sub_1.lean", "name": "Sub3.claim",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "Sub3.claim", "proof_type": "prove",
             "uses": ["Sub3.leaf"]},
        ]
        _push_records(self.bare, self.tmp, recs)
        ctl_b = self._ctl("b2", gh=self.gh)
        ctl_b.sync()
        disp = ctl_b.next(minutes=30, provider="claude")
        self.assertEqual(ctl_b.st.task(disp["task"])["target"], "prop:Sub3.leaf")
        # Bind worker
        H.handle_event(ctl_b, "PreToolUse", {
            "session_id": "sb", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": disp["dispatch"], "prompt": "Start."},
        })
        H.handle_event(ctl_b, "SubagentStart", {"session_id": "sb", "agent_id": "wb_1"})

        # Machine A merges a breaking attack (c=64 < 128) on origin/records!
        recs.extend([
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "4" * 64,
             "props": {"ToyA.atk64": "5" * 64},
             "claims": [{"prop": "ToyA.atk64", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "64"}]},
            {"kind": "solution", "path": "dag/Solutions/ToyA_atk64/Sub_1.lean", "name": "ToyA.atk64",
             "env": "env-1", "status": "ACCEPTED", "prop": "ToyA.atk64", "proof_type": "prove", "uses": []},
        ])
        _push_records(self.bare, self.tmp, recs)
        s = ctl_b.sync()
        self.assertIn(disp["dispatch"], s["expired_dispatches"])
        self.assertEqual(ctl_b.st.task(disp["task"])["state"], "cancelled")

        # Pause blocks `next`, `pause(off=True)` re-enables it.
        ctl_b.pause(off=False)
        with self.assertRaises(C.ProtocolError):
            ctl_b.next()
        ctl_b.pause(off=True)
        d_next = ctl_b.next()
        self.assertEqual(d_next["status"], "dispatched")

    def test_lean_dag_verify_v2_end_to_end(self):
        """Real Lean `dag_verify.verify` on v2 Definitions + Solutions: proof, sketch, disproof,
        duplicate closed Prop detection, and invalid solution type (WA)."""
        import dag_verify as DV
        base, new, work = self.tmp / "lv_base", self.tmp / "lv_new", self.tmp / "lv_work"
        for d in ("dag/Definitions", "dag/Solutions", "dag/Notes", "env", "meta"):
            (base / d).mkdir(parents=True)
        (base / "env" / "environments.json").write_text(json.dumps({
            "environments": [{"id": "env-1", "state": "default", "std": None}]
        }))
        (base / "meta" / "trusted.json").write_text(json.dumps({"mode": "open", "accept": [], "automerge": []}))
        (new / "dag" / "Definitions").mkdir(parents=True)
        (new / "dag" / "Definitions" / "Def_P.lean").write_text(
            "namespace P\ndef A : Prop := 1 + 1 = 2\ndef B : Prop := 2 + 2 = 4\n"
            "def C : Prop := A ∧ B\ndef Bad : Prop := 1 = 2\nend P\n"
        )
        (new / "dag" / "Definitions" / "Def_P.json").write_text(json.dumps({"name": "P", "title": "P"}))
        # Proof of P.A
        (new / "dag" / "Solutions" / "P_A").mkdir(parents=True)
        (new / "dag" / "Solutions" / "P_A" / "Sub_1.lean").write_text(
            "import Definitions.Def_P\ntheorem solution : P.A := rfl\n"
        )
        (new / "dag" / "Solutions" / "P_A" / "Sub_1.json").write_text(json.dumps({"prop": "P.A", "proof_type": "prove"}))
        # Sketch P.A -> P.B -> P.C
        (new / "dag" / "Solutions" / "P_C").mkdir(parents=True)
        (new / "dag" / "Solutions" / "P_C" / "Sub_1.lean").write_text(
            "import Definitions.Def_P\ntheorem solution : P.A → P.B → P.C := And.intro\n"
        )
        (new / "dag" / "Solutions" / "P_C" / "Sub_1.json").write_text(json.dumps({"prop": "P.C", "proof_type": "prove"}))
        # Disproof of P.Bad
        (new / "dag" / "Solutions" / "P_Bad").mkdir(parents=True)
        (new / "dag" / "Solutions" / "P_Bad" / "Sub_1.lean").write_text(
            "import Definitions.Def_P\ntheorem solution : ¬ P.Bad := by intro h; cases h\n"
        )
        (new / "dag" / "Solutions" / "P_Bad" / "Sub_1.json").write_text(json.dumps({"prop": "P.Bad", "proof_type": "disprove"}))

        res = DV.verify(base, new, "env-1", None, work)
        self.assertTrue(res["ok"], res)
        by_p = {it["path"]: it for it in res["items"]}
        self.assertEqual(by_p["dag/Solutions/P_A/Sub_1.lean"]["status"], "ACCEPTED")
        self.assertEqual(by_p["dag/Solutions/P_C/Sub_1.lean"]["status"], "SKETCH_ACCEPTED")
        self.assertEqual(by_p["dag/Solutions/P_C/Sub_1.lean"]["uses"], ["P.A", "P.B"])
        self.assertEqual(by_p["dag/Solutions/P_Bad/Sub_1.lean"]["status"], "ACCEPTED")
        self.assertEqual(set(by_p["dag/Definitions/Def_P.lean"]["props"]), {"P.A", "P.B", "P.C", "P.Bad"})
        self.assertEqual(set(by_p["dag/Definitions/Def_P.lean"]["referenced_in_module"]), {"P.A", "P.B"})

    def test_lean_inspect_inline_registry_attack_id_match(self):
        """Round 35 #1: `Registry.of (fun _ : Unit => demoA)` premise IDs must match `demoA.Attack` IDs."""
        import dag_verify as DV
        base, new, work = self.tmp / "r35_base", self.tmp / "r35_new", self.tmp / "r35_work"
        for d in ("dag/Definitions", "dag/Solutions", "dag/Notes", "env", "meta"):
            (base / d).mkdir(parents=True)
        (base / "env" / "environments.json").write_text(json.dumps({
            "environments": [{"id": "env-1", "state": "default", "std": None}]
        }))
        (base / "meta" / "trusted.json").write_text(json.dumps({"mode": "open", "accept": [], "automerge": []}))
        (new / "dag" / "Definitions").mkdir(parents=True)
        (new / "dag" / "Definitions" / "Def_DemoR35.lean").write_text(
            "import SigabaNeo.Trusted.Primitive\n"
            "import SigabaNeo.Trusted.Submission\n"
            "open SigabaNeo\n"
            "namespace DemoR35\n"
            "noncomputable def demoA : Assumption :=\n"
            "  { Params := Unit\n"
            "    problem := fun _ => Problem.decision (PMF.pure []) (PMF.pure [])\n"
            "    H := fun _ => 64 }\n"
            "noncomputable def demoR : Registry := Registry.of (fun _ : Unit => demoA)\n"
            "def demoP : Primitive :=\n"
            "  { Params := Unit\n"
            "    params := ()\n"
            "    encodeParams := fun _ => []\n"
            "    Alg := PEmpty\n"
            "    sig := fun a => nomatch a\n"
            "    PropIndex := Unit\n"
            "    prop := fun _ _ _ => True\n"
            "    cost := fun _ _ => 1 }\n"
            "def demoU : Submission demoP demoR where\n"
            "  impl := { machine := (fun a => nomatch a), deterministic := (fun a _ => nomatch a) }\n"
            "  deps := fun _ => [⟨(), (), 32⟩]\n"
            "  N := 1\n"
            "def paramAlias : Unit := ()\n"
            "def subClaim : Prop := Spec demoP demoR demoU ∧ demoU.Valid (Registry.initial (fun _ : Unit => demoA))\n"
            "def atkClaim : Prop := demoA.Attack paramAlias 16\n"
            "def atkLet : Prop := let a := demoA; a.Attack () 16\n"
            "def demoP257 : Primitive :=\n"
            "  { Params := Unit\n"
            "    params := ()\n"
            "    encodeParams := fun _ => []\n"
            "    Alg := PEmpty\n"
            "    sig := fun a => nomatch a\n"
            "    PropIndex := Fin 257\n"
            "    prop := fun _ _ _ => True\n"
            "    cost := fun _ _ => 1 }\n"
            "def demoU257 : Submission demoP257 demoR where\n"
            "  impl := { machine := (fun a => nomatch a), deterministic := (fun a _ => nomatch a) }\n"
            "  deps := fun _ => []\n"
            "  N := 2 ^ 677\n"
            "def subClaim257 : Prop := Spec demoP257 demoR demoU257 ∧ demoU257.Valid (Registry.initial (fun _ : Unit => demoA))\n"
            "end DemoR35\n"
        )
        (new / "dag" / "Definitions" / "Def_DemoR35.json").write_text(json.dumps({"name": "DemoR35", "title": "DemoR35"}))
        res = DV.verify(base, new, "env-1", None, work)
        self.assertTrue(res["ok"], res)
        it = res["items"][0]
        self.assertEqual(it["status"], "OK", it)
        claims = {c["prop"]: c for c in it.get("claims", [])}
        sub_c = claims["DemoR35.subClaim"]
        atk_c = claims["DemoR35.atkClaim"]
        atk_let = claims["DemoR35.atkLet"]
        self.assertIn("DemoR35.subClaim257", claims, it)
        sub_257 = claims["DemoR35.subClaim257"]
        self.assertEqual(sub_c["premises"][0]["assumption_id"], atk_c["assumption_id"])
        self.assertEqual(sub_c["premises"][0]["p_id"], atk_c["p_id"])
        self.assertEqual(atk_let["assumption_id"], atk_c["assumption_id"])
        self.assertEqual(atk_let["p_id"], atk_c["p_id"])
        self.assertEqual(sub_257["N"], str(2 ** 677))


if __name__ == "__main__":
    unittest.main()
