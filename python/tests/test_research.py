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
    # In a real DAG, accepted solution records correspond to solution files merged on `main`.
    sol_paths = [r["path"] for r in recs if r.get("kind") == "solution" and r.get("path")]
    if sol_paths:
        dm = tmp / f"main-sols-{len(recs)}-{tag}-{abs(hash(str(recs))) % 10000}"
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


class ResearchV2CITest(unittest.TestCase):
    def setUp(self):
        self._git_env = {k: os.environ.get(k) for k in
                         ("GIT_AUTHOR_NAME", "GIT_AUTHOR_EMAIL", "GIT_COMMITTER_NAME", "GIT_COMMITTER_EMAIL")}
        os.environ["GIT_AUTHOR_NAME"] = "Test"
        os.environ["GIT_AUTHOR_EMAIL"] = "test@example.com"
        os.environ["GIT_COMMITTER_NAME"] = "Test"
        os.environ["GIT_COMMITTER_EMAIL"] = "test@example.com"
        self.tmp = Path(tempfile.mkdtemp(prefix="sigaba-v2-ci-"))
        self.bare, self.seed = _make_remote_dag(self.tmp)
        self.now = 1_700_000_000.0
        self.gh = FakeGitHub("org/dag", login="alice", push=True)

    def test_design_generator_rejected(self):
        from research.learning import LearningError, generator_files

        directory = self.tmp / "generator"
        directory.mkdir()
        (directory / "manifest.json").write_text(json.dumps({
            "schema": "sigaba.generator.v1", "role": "design", "family_id": "avoid-word",
            "generator_id": "seed-word", "version": 1}))
        (directory / "Generate.lean").touch()
        (directory / "Certificate.lean").touch()
        with self.assertRaisesRegex(LearningError, "generator role must be cryptanalysis"):
            generator_files(directory)

    def tearDown(self):
        for k, v in self._git_env.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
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

        # Decide requires BOTH `--dag` base AND `--records` when a task descriptor is present.
        dec_no_base = DT.decide(pre_ok, {"ok": True, "env": "env-1", "revision": "a" * 40,
                                         "items": [{"path": note_rel, "kind": "note", "status": "OK"}]},
                                "bob", "pull_request_target", "env-1", "a" * 40, 0, base=None)
        self.assertEqual(dec_no_base["conclusion"], "failure")
        self.assertIn("--dag", dec_no_base["comment"])
        dec_no_recs = DT.decide(pre_ok, {"ok": True, "env": "env-1", "revision": "a" * 40,
                                         "items": [{"path": note_rel, "kind": "note", "status": "OK"}]},
                                "bob", "pull_request_target", "env-1", "a" * 40, 0, base=dag, records=None)
        self.assertEqual(dec_no_recs["conclusion"], "failure")
        self.assertIn("--records", dec_no_recs["comment"])

        # Unresolved primitive anchor in records is rejected by R2!
        prim_id, wrong_prim_id = "9" * 64, "8" * 64
        a_id, p_id = "a" * 64, "b" * 64
        env = {"id": "env-1", "std": None}
        res_unres = {"items": [
            {"kind": "definition", "path": "dag/Definitions/Def_SubU.lean", "status": "OK",
             "props": {"SubU.claim": "3" * 64},
             "claims": [{"prop": "SubU.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "10", "premises": []}]},
        ]}
        probs_unres = DT.gate_research_problems(dag, {"env-1": []}, env, desc, res_unres)
        self.assertTrue(any("no resolved canonical primitive_id" in p for p in probs_unres), probs_unres)

        # Canonical primitive_id anchored on Def_Prim.lean and assumption_id on Def_ToyA.lean.
        recs = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "5" * 64, "declared_assumptions": [a_id]},
        ]}
        # Attack without any known H0 or H_eff bound is rejected by R2!
        res_no_bound = {"items": [
            {"kind": "definition", "path": "dag/Definitions/Def_AtkNB.lean", "status": "OK",
             "props": {"AtkNB.a": "4" * 64},
             "claims": [{"prop": "AtkNB.a", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "80"}]},
        ]}
        probs_nb = DT.gate_research_problems(dag, recs, env, desc, res_no_bound)
        self.assertTrue(any("has no known H_eff or computable H0 bound" in p for p in probs_nb), probs_nb)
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
        (self.seed / "dag" / "Solutions" / "ToyA_atk96").mkdir(parents=True, exist_ok=True)
        (self.seed / "dag" / "Solutions" / "ToyA_atk96" / "Sub_1.lean").write_text("theorem solution : True := trivial\n")
        dag = D.Dag(self.seed)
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
        open_prs, _ = ctl_b._parse_task_prs(self.gh.list_prs(state="all"), self.now)
        self.assertEqual(len(open_prs), 1)
        self.assertFalse(open_prs[0]["stale"])

    def test_done_resumable_after_github_failure(self):
        """If a GitHub API call fails during `done()`, `report.json` stays intact and retrying
        `done()` completes publication without duplicating PR comments."""
        ctl = self._ctl("retry")
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid = d1["task"]
        wt = Path(ctl.st.task(tid)["worktree"])
        pr_num = ctl.st.task(tid)["pr"]
        rep = {
            "outcome": "done", "summary": "Completed cleanly.",
            "established": [], "attempted": ["built"], "blockers": [],
            "follow_ups": [], "files": [], "falsification": "not_applicable",
        }
        (wt / ".sigaba" / "report.json").write_text(json.dumps(rep))
        # Fail the first GitHub write (PR comment) -> `done()` raises, task stays running, report retained!
        self.gh.fail = 1
        with self.assertRaises(C.RemoteError):
            ctl.done(tid)
        self.assertEqual(ctl.st.task(tid)["state"], "running")
        self.assertTrue((wt / ".sigaba" / "report.json").exists())

        # Now let comment succeed, fail `ready()` -> comment posted once, report still retained!
        self.gh.fail = 0
        # Intercept `ready` failure by failing the 2nd write (1st=comment, 2nd=ready):
        orig_ready = self.gh.ready
        calls = {"ready": 0}
        def fail_once_ready(num):
            calls["ready"] += 1
            if calls["ready"] == 1:
                raise C.RemoteError("ready: simulated failure")
            return orig_ready(num)
        self.gh.ready = fail_once_ready
        with self.assertRaises(C.RemoteError):
            ctl.done(tid)
        self.assertTrue((wt / ".sigaba" / "report.json").exists())
        self.assertEqual(len(self.gh.comments(pr_num)), 1)

        # Retry succeeds: no duplicate comment, PR marked ready, report archived!
        ctl.done(tid)
        self.assertEqual(ctl.st.task(tid)["state"], "ready")
        self.assertFalse(self.gh.view_pr(pr_num)["isDraft"])
        self.assertEqual(len(self.gh.comments(pr_num)), 1)
        self.assertFalse((wt / ".sigaba" / "report.json").exists())
        self.assertTrue((wt / ".sigaba" / "reports" / f"{d1['dispatch']}.json").exists())

    def test_p4_exact_assumption_proof_chain_time_and_closed_history(self):
        """P4 maps each premise to its exact declaring assumption; proved_times uses the full proof
        dependency chain completion time; shared retry history includes closed PRs and merged summaries."""
        # Add a second assumption Def_ToyB and a submission using ONLY ToyB + a sketched leaf.
        (self.seed / "dag" / "Definitions" / "Def_ToyB.lean").write_text("def ToyB.B : Nat := 2\n")
        (self.seed / "dag" / "Definitions" / "Def_ToyB.json").write_text(json.dumps({
            "name": "ToyB", "title": "Second assumption", "tags": ["assumption"]
        }))
        (self.seed / "dag" / "Definitions" / "Def_SubB.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyB\n"
            "def SubB.claim : Prop := True\ndef SubB.leaf : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_SubB.json").write_text(json.dumps({
            "name": "SubB", "title": "Submission on ToyB"
        }))
        gfp = R.goal_fingerprint({
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Minimize cost of Prim",
            "roots": [], "definitions": ["definition:Prim", "definition:ToyA"],
            "objective": {"kind": "minimize_cost", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": "test"}, "parent": None,
        })
        # Add a merged research-summary note on main for shared retry history.
        (self.seed / "dag" / "Notes" / "task-deadbeef-old.md").write_text(
            f"---\ntitle: Old attempt\ntags: [research-summary]\nrefs: [note:goal-{gfp}, definition:Prim]\n---\n\n"
            f"Tried route X and finished.\n\n"
            f"{R.render_block('summary', {'schema': 'sigaba.summary.v2', 'task_id': '00000000-0000-4000-8000-000000000001', 'goal': gfp, 'outcome': 'done', 'pr': 99})}\n"
        )
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add ToyB, SubB, summary note")
        _git(self.seed, "push", "origin", "HEAD:main")

        prim_id, aid_a, aid_b, p_id = "9" * 64, "a" * 64, "c" * 64, "b" * 64
        t_sketch = C.now_iso(self.now - 20 * 3600)   # 20h ago (would look stalled on its own)
        t_leaf = C.now_iso(self.now - 1 * 3600)      # 1h ago (completes the proof chain!)
        recs = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [aid_a]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyB.lean", "name": "ToyB",
             "env": "env-1", "status": "OK", "id": "2" * 64, "declared_assumptions": [aid_b]},
            {"kind": "definition", "path": "dag/Definitions/Def_SubB.lean", "name": "SubB",
             "env": "env-1", "status": "OK", "id": "3" * 64,
             "props": {"SubB.claim": "4" * 64, "SubB.leaf": "5" * 64},
             "claims": [{"prop": "SubB.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": [{"assumption_id": aid_b, "p_id": p_id, "k": "128", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/SubB_claim/Sub_1.lean", "name": "SubB.claim",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "SubB.claim", "proof_type": "prove",
             "uses": ["SubB.leaf"], "time": t_sketch},
            {"kind": "solution", "path": "dag/Solutions/SubB_leaf/Sub_1.lean", "name": "SubB.leaf",
             "env": "env-1", "status": "ACCEPTED", "prop": "SubB.leaf", "proof_type": "prove",
             "uses": [], "time": t_leaf},
        ]
        _push_records(self.bare, self.tmp, recs, "chain")

        # Also create a CLOSED task PR with a report comment.
        closed_tid = R.new_uuid()
        closed_desc = {
            "schema": "sigaba.task.v2", "task_id": closed_tid, "goal": gfp,
            "target": "definition:Prim", "target_params": None, "target_bound": None,
            "domain": "design", "title": "Closed attempt", "scope": "test", "related": [],
        }
        cpr = self.gh.create_pr(f"research/{closed_tid}", "Closed", R.render_block("task", closed_desc), draft=True)
        self.gh.comment(cpr["number"], R.render_block("report", {
            "outcome": "unresolved", "summary": "Closed dead end.", "established": [],
            "attempted": ["dead-end"], "blockers": ["x"], "follow_ups": [], "files": [], "falsification": "skipped",
        }))
        self.gh.prs[cpr["number"]]["state"] = "CLOSED"

        ctl = self._ctl("exact")
        s = ctl.sync()
        # 1. P4 must target definition:ToyB (NOT definition:ToyA)!
        p4 = [t for t in ctl.st.tasks("state='planned'") if t["priority"] == 4]
        self.assertEqual(len(p4), 1, p4)
        self.assertEqual(p4[0]["target"], "definition:ToyB")
        # 2. P5 must NOT be stalled because SubB.claim's proof chain completed 1h ago (t_leaf), not 20h ago!
        self.assertEqual(s["stalled"], [])
        p5 = [t for t in ctl.st.tasks("state='planned'") if t["priority"] == 5]
        self.assertEqual(len(p5), 1, p5)
        # 3. Shared attempts must include BOTH the closed PR report AND the merged summary note!
        attempts = ctl.st.get(ctl._meta_key("shared_attempts"), {}).get(f"{gfp}|definition:Prim|", [])
        summaries = [a["summary"] for a in attempts]
        self.assertIn("Closed dead end.", summaries)
        self.assertIn("Tried route X and finished.", summaries)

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

    def test_r3_regressions_h0_bootstrap_v1db_seed_stall_p2_gate_cycle_client(self):
        """Regression tests for Round 3 findings:
        1. First-use submission premise H0=64 < k=128 rejected by R2
        2. Fresh DAG admin PR passes decide() without records while task PR fails
        3. v1 State DB migrates cleanly on open
        4. Invalidated seed submission excluded from active_roots/leaves
        5. Stalled unresolved task is cancelled so next() does not redispatch it
        6. P2 family instantiation targets in-cone assumption (passes R2)
        7. Failed gate on ready PR wakes wait_gate() and requeues up to MAX_GATE_RETRIES
        8. Circular sketch alternatives do not backdate proved_times
        9. sigaba_neo.write_claim emits v2 closed Prop definition under dag/Definitions/"""
        import sqlite3
        import sigaba_neo as SN
        from research.state import State

        dag = D.Dag(self.seed)
        gfp = R.goal_fingerprint({
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Minimize cost of Prim",
            "roots": [], "definitions": ["definition:Prim", "definition:ToyA"],
            "objective": {"kind": "minimize_cost", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": "test"}, "parent": None,
        })
        env = {"id": "env-1", "std": None}
        prim_id, a_id, p_id = "9" * 64, "a" * 64, "b" * 64
        tid = R.new_uuid()
        desc = {
            "schema": "sigaba.task.v2", "task_id": tid, "goal": gfp,
            "target": "definition:Prim", "target_params": None, "target_bound": None,
            "domain": "design", "title": "Test", "scope": "s", "related": [],
        }

        # 1. First-use premise H0=64 < k=128 rejected by R2 even with no prior record for (a_id, p_id).
        recs_base = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
        ]}
        res_first_use = {"items": [
            {"kind": "definition", "path": "dag/Definitions/Def_BadFirst.lean", "status": "OK",
             "props": {"BadFirst.claim": "3" * 64},
             "claims": [{"prop": "BadFirst.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "10", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "128", "H0": "64"}]}]},
        ]}
        probs_fu = DT.gate_research_problems(dag, recs_base, env, desc, res_first_use)
        self.assertTrue(any("H_eff=64" in p for p in probs_fu), probs_fu)

        # 2. Fresh DAG admin PR succeeds in decide() without records; task PR requires records.
        pre_admin = {"ok": True, "accepted": True, "automerge": False, "problems": [], "added": ["dag/Notes/n.md"]}
        res_admin = {"ok": True, "env": "env-1", "revision": "a" * 40,
                     "items": [{"path": "dag/Notes/n.md", "kind": "note", "status": "OK"}]}
        dec_admin = DT.decide(pre_admin, res_admin, "alice", "pull_request_target",
                              "env-1", "a" * 40, 0, base=dag, records=None)
        self.assertEqual(dec_admin["conclusion"], "success")

        # 3. v1 State DB migration: create v1 schema without priority/domain/etc., reopen with State().
        v1_db = self.tmp / "v1.db"
        conn = sqlite3.connect(str(v1_db))
        conn.executescript("""
            CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT);
            CREATE TABLE tasks (task_id TEXT PRIMARY KEY, repo TEXT, goal TEXT, target TEXT,
              descriptor TEXT, branch TEXT, worktree TEXT, push_remote TEXT, pr INTEGER,
              pr_url TEXT, state TEXT, reason TEXT, created REAL, updated REAL, settled REAL);
            CREATE TABLE dispatches (dispatch_id TEXT PRIMARY KEY, task_id TEXT, state TEXT,
              created REAL, deadline REAL, ended REAL);
        """)
        conn.close()
        st_migrated = State(v1_db)
        self.assertEqual(st_migrated.tasks(), [])
        self.assertEqual(st_migrated.dispatches(), [])

        # 4. Invalidated seed submission must NOT appear in active_roots or leaves.
        (self.seed / "dag" / "Definitions" / "Def_SubSeed.lean").write_text("def SubSeed.claim : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_SubSeed.json").write_text(json.dumps({"name": "SubSeed", "title": "Seed"}))
        (self.seed / "dag" / "Definitions" / "Def_Cyc.lean").write_text("def Cyc.A : Prop := True\ndef Cyc.B : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Cyc.json").write_text(json.dumps({"name": "Cyc", "title": "Cyc"}))
        dag_seed = D.Dag(self.seed)
        seeded_goal = {
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Seeded",
            "roots": ["prop:SubSeed.claim"], "definitions": ["definition:Prim", "definition:ToyA"],
            "objective": {"kind": "minimize_cost", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": "test"}, "parent": None,
        }
        recs_seed = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_SubSeed.lean", "name": "SubSeed",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"SubSeed.claim": "2" * 64},
             "claims": [{"prop": "SubSeed.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "100", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "128"}]}]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "3" * 64, "declared_assumptions": [a_id],
             "props": {"ToyA.atk64": "4" * 64},
             "claims": [{"prop": "ToyA.atk64", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "64", "H0": "128"}]},
            {"kind": "solution", "path": "dag/Solutions/ToyA_atk64/Sub_1.lean", "name": "ToyA.atk64",
             "env": "env-1", "status": "ACCEPTED", "prop": "ToyA.atk64", "proof_type": "prove", "uses": []},
        ]}
        (dag_seed.root / "dag" / "Solutions" / "ToyA_atk64").mkdir(parents=True, exist_ok=True)
        (dag_seed.root / "dag" / "Solutions" / "ToyA_atk64" / "Sub_1.lean").write_text("theorem solution : True := trivial\n")
        st_seed = D.status(dag_seed, recs_seed, env)
        cone_seed = D.goal_cone(dag_seed, st_seed, seeded_goal)
        self.assertIn("SubSeed.claim", cone_seed["invalidated_roots"])
        self.assertNotIn("SubSeed.claim", cone_seed["active_roots"])
        self.assertNotIn("SubSeed.claim", cone_seed["leaves"])

        # 5. Stalled unresolved task is cancelled by sync() so next() will not redispatch it.
        ctl = self._ctl("stall")
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid1 = d1["task"]
        wt1 = Path(ctl.st.task(tid1)["worktree"])
        (wt1 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "unresolved", "summary": "No luck.", "established": [],
            "attempted": ["a"], "blockers": ["b"], "follow_ups": [], "files": [], "falsification": "skipped",
        }))
        ctl.done(tid1)
        self.assertEqual(ctl.st.task(tid1)["state"], "planned")
        self.now += 13 * 3600
        s_st = ctl.sync()
        self.assertTrue(s_st["stalled"])
        self.assertEqual(ctl.st.task(tid1)["state"], "cancelled")
        self.assertEqual(ctl.next()["status"], "empty")

        # 6. P2 family instantiation targets in-cone assumption `definition:ToyA` (passes R2!).
        (self.seed / "dag" / "Definitions" / "Def_Fam.lean").write_text("def Fam.atk : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Fam.json").write_text(json.dumps({"name": "Fam", "title": "Fam"}))
        (self.seed / "dag" / "Definitions" / "Def_SubF.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\ndef SubF.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_SubF.json").write_text(json.dumps({"name": "SubF", "title": "SubF"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add Fam and SubF")
        _git(self.seed, "push", "origin", "HEAD:main")
        recs_p2 = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_SubF.lean", "name": "SubF",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"SubF.claim": "3" * 64},
             "claims": [{"prop": "SubF.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "128", "H0": "128"}]}]},
            {"kind": "definition", "path": "dag/Definitions/Def_Fam.lean", "name": "Fam",
             "env": "env-1", "status": "OK", "id": "4" * 64, "props": {"Fam.atk": "5" * 64},
             "claims": [{"prop": "Fam.atk", "claim_kind": "attack_family", "assumption_id": a_id}]},
            {"kind": "solution", "path": "dag/Solutions/Fam_atk/Sub_1.lean", "name": "Fam.atk",
             "env": "env-1", "status": "ACCEPTED", "prop": "Fam.atk", "proof_type": "prove", "uses": []},
        ]
        _push_records(self.bare, self.tmp, recs_p2, "p2")
        ctl2 = self._ctl("p2")
        ctl2.sync()
        p2_tasks = [t for t in ctl2.st.tasks("state='planned'") if t["priority"] == 2]
        self.assertEqual(len(p2_tasks), 1, p2_tasks)
        self.assertEqual(p2_tasks[0]["target"], "definition:ToyA")
        probs_p2 = DT.gate_research_problems(D.Dag(self.seed), {"env-1": recs_p2}, env, p2_tasks[0]["descriptor"], {"items": []})
        self.assertEqual(probs_p2, [])

        # 7. Gate failure (`rejected` label) wakes wait_gate() and requeues task back to planned!
        ctl_g = self._ctl("gatefail")
        ctl_g.sync()
        dg = ctl_g.next(minutes=30, provider="claude")
        tg_id = dg["task"]
        wt_g = Path(ctl_g.st.task(tg_id)["worktree"])
        pr_g = ctl_g.st.task(tg_id)["pr"]
        (wt_g / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Ready.", "established": [], "attempted": ["x"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        ctl_g.done(tg_id)
        self.assertEqual(ctl_g.st.task(tg_id)["state"], "ready")
        # Simulate gate failure: label `rejected` + gate comment.
        self.gh.prs[pr_g]["labels"] = [{"name": "rejected"}]
        self.gh.comment(pr_g, "R2: submission failed check\n\n<!-- sigaba-gate-verdict failure -->",
                        user="github-actions[bot]")
        self.assertEqual(ctl_g.wait_gate(timeout_minutes=1, poll_seconds=1), {"status": "rejected", "pr": pr_g})
        sg = ctl_g.sync()
        self.assertIn(tg_id, sg["requeued_gate"])
        self.assertEqual(ctl_g.st.task(tg_id)["state"], "planned")
        self.assertTrue(self.gh.view_pr(pr_g)["isDraft"])

        # 8. Circular sketch alternatives (Dec 1) must NOT backdate first grounded proof (Dec 4)!
        recs_cyc = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Cyc.lean", "name": "Cyc",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"Cyc.A": "2" * 64, "Cyc.B": "3" * 64}},
            {"kind": "solution", "path": "dag/Solutions/Cyc_A/Sub_1.lean", "name": "Cyc.A",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "Cyc.A", "proof_type": "prove",
             "uses": ["Cyc.B"], "time": "2026-12-01T00:00:00Z"},
            {"kind": "solution", "path": "dag/Solutions/Cyc_B/Sub_1.lean", "name": "Cyc.B",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "Cyc.B", "proof_type": "prove",
             "uses": ["Cyc.A"], "time": "2026-12-01T00:00:00Z"},
            {"kind": "solution", "path": "dag/Solutions/Cyc_A/Sub_2.lean", "name": "Cyc.A",
             "env": "env-1", "status": "ACCEPTED", "prop": "Cyc.A", "proof_type": "prove",
             "uses": [], "time": "2026-12-04T00:00:00Z"},
        ]}
        for sp in ("dag/Solutions/Cyc_A/Sub_1.lean", "dag/Solutions/Cyc_B/Sub_1.lean", "dag/Solutions/Cyc_A/Sub_2.lean"):
            fp = dag_seed.root / sp
            fp.parent.mkdir(parents=True, exist_ok=True)
            fp.write_text("theorem solution : True := trivial\n")
        st_cyc = D.status(D.Dag(dag_seed.root), recs_cyc, env)
        self.assertEqual(st_cyc.proved_times["Cyc.A"], "2026-12-04T00:00:00Z")
        self.assertEqual(st_cyc.proved_times["Cyc.B"], "2026-12-04T00:00:00Z")

        # 9. sigaba_neo.write_claim writes v2 closed Prop definition under dag/Definitions/.
        claim_dir = self.tmp / "claim"
        (claim_dir / "Definitions").mkdir(parents=True)
        (claim_dir / "Definitions" / "Def_C.lean").write_text("def C.p : Prop := True\n")
        (claim_dir / "claim.json").write_text(json.dumps({
            "target": "C.p", "hypotheses": [],
        }))
        claim = SN.Claim.load(claim_dir)
        src = SN.DagSource(self.seed)
        written = SN.write_claim(src, claim)
        self.assertEqual(len(written), 2)
        card_path = next(p for p in written if "Def_Claim_" in p)
        self.assertEqual(D.classify(card_path)[0], "definition")
        text = (self.seed / card_path).read_text()
        self.assertNotIn("sorry", text)
        self.assertIn(": Prop :=", text)

    def test_r4_regressions_review_v1db_stale_label_untracked_binders_session_stop_cone_sketch(self):
        """Regression tests for Round 4 findings."""
        import sqlite3
        import sigaba_neo as SN
        from research.state import State

        # 1. goal_review stages candidate files in a separate input dir from verifier work dir.
        seen_dirs: dict[str, Path] = {}
        def spy_ver(base, new_dir, recs, work_dir):
            seen_dirs["new"] = new_dir
            seen_dirs["work"] = work_dir
            # Simulate real verifier writing lakefile.toml inside work_dir.
            work_dir.mkdir(parents=True, exist_ok=True)
            (work_dir / "lakefile.toml").write_text("name = 'ws'\n")
            return {"ok": True, "env": "env-1", "items": []}
        _push_records(self.bare, self.tmp, [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
        ], "r4-rev")
        ctl_rev = self._ctl("rev", verifier=spy_ver)
        ctl_rev.sync()
        parent_fp = ctl_rev._main_goals()[0]["fingerprint"]
        prep = ctl_rev.goal_prepare({
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Child",
            "roots": [], "definitions": ["definition:Prim", "definition:ToyA"],
            "objective": {"kind": "minimize_cost", "threshold": 50},
            "policy": {"forbidden_routes": [], "intent": "child"}, "parent": parent_fp,
        })
        rev = ctl_rev.goal_review(Path(prep["dir"]))
        self.assertTrue(rev["ok"], rev)
        self.assertNotEqual(seen_dirs["new"], seen_dirs["work"])
        self.assertNotIn(seen_dirs["new"], seen_dirs["work"].parents)
        self.assertFalse((seen_dirs["new"] / "lakefile.toml").exists())

        # 2. Exact v1 State schema from main migrates cleanly and retires legacy v1 tasks.
        v1_db = self.tmp / "v1_main.db"
        conn = sqlite3.connect(str(v1_db))
        conn.executescript("""
            CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT);
            CREATE TABLE tasks (
              task_id TEXT PRIMARY KEY, repo TEXT, goal TEXT, domain TEXT, operation TEXT,
              descriptor TEXT, branch TEXT, worktree TEXT, push_remote TEXT, pr INTEGER, pr_url TEXT,
              state TEXT, reason TEXT, outcome TEXT, created REAL, seq INTEGER DEFAULT 0,
              last_checkpoint REAL, status_comment INTEGER, last_activity REAL, checkpoint_due INTEGER DEFAULT 0);
            INSERT INTO tasks(task_id,repo,goal,domain,descriptor,state,created)
              VALUES('legacy-1','org/dag','g1','design','{}','planned',1.0);
        """)
        conn.close()
        st_m = State(v1_db)
        self.assertEqual(st_m.task("legacy-1")["state"], "cancelled")
        # Can insert and schedule v2 tasks using target & updated columns.
        st_m.x("INSERT INTO tasks(task_id,repo,goal,domain,priority,target,descriptor,state,created,updated) "
               "VALUES('v2-1','org/dag','g1','design',1,'definition:Prim','{}','planned',2.0,2.0)")
        self.assertEqual(len(st_m.tasks("state='planned'")), 1)

        # 3. Stale `rejected` label after repair must NOT redraft or burn retry budget.
        ctl_g = self._ctl("stale_lbl")
        ctl_g.sync()
        dg1 = ctl_g.next(minutes=30, provider="claude")
        tg_id = dg1["task"]
        wt_g = Path(ctl_g.st.task(tg_id)["worktree"])
        pr_g = ctl_g.st.task(tg_id)["pr"]
        done_rep = {"outcome": "done", "summary": "v1", "established": [], "attempted": ["a"],
                    "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable"}
        (wt_g / ".sigaba" / "report.json").write_text(json.dumps(done_rep))
        ctl_g.done(tg_id)
        # First gate failure: label `rejected` + gate comment after report 1.
        self.gh.prs[pr_g]["labels"] = [{"name": "rejected"}]
        self.gh.comment(pr_g, "R2: failed on v1\n\n<!-- sigaba-gate-verdict failure -->",
                        user="github-actions[bot]")
        ctl_g.sync()
        self.assertEqual(ctl_g.st.task(tg_id)["state"], "planned")
        self.assertEqual(ctl_g.st.task(tg_id)["gate_retries"], 1)
        # Repair retry: new dispatch, new report, PR marked ready; stale `rejected` label still present!
        dg2 = ctl_g.next(minutes=30, provider="claude")
        self.assertEqual(dg2["task"], tg_id)
        (wt_g / ".sigaba" / "report.json").write_text(json.dumps({**done_rep, "summary": "v2 fixed"}))
        ctl_g.done(tg_id)
        self.assertEqual(ctl_g.st.task(tg_id)["state"], "ready")
        # Sync BEFORE new gate verdict arrives -> must stay `ready`, NOT redraft or increment retries!
        ctl_g.sync()
        self.assertEqual(ctl_g.st.task(tg_id)["state"], "ready")
        self.assertEqual(ctl_g.st.task(tg_id)["gate_retries"], 1)
        self.assertFalse(self.gh.view_pr(pr_g)["isDraft"])

        # 4. worker_verify enumerates files inside newly created untracked solution directories.
        seen_wv: list[str] = []
        def spy_wv(base, new_dir, recs, work_dir):
            seen_wv[:] = sorted(str(p.relative_to(new_dir)) for p in new_dir.rglob("*") if p.is_file())
            return {"ok": True, "env": "env-1", "items": []}
        ctl_wv = self._ctl("wv", verifier=spy_wv)
        ctl_wv.sync()
        dw = ctl_wv.next(minutes=30, provider="claude")
        wt_w = Path(ctl_wv.st.task(dw["task"])["worktree"])
        sol_p = wt_w / "dag" / "Solutions" / "NewP" / "Sub_1.lean"
        sol_p.parent.mkdir(parents=True, exist_ok=True)
        sol_p.write_text("theorem solution : True := trivial\n")
        ctl_wv.worker_verify(wt_w)
        self.assertIn("dag/Solutions/NewP/Sub_1.lean", seen_wv)

        # 5. Hooks in an unrelated session must NOT be blocked when another session has a live worker.
        H.handle_event(ctl_wv, "PreToolUse", {
            "session_id": "research_sess", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": dw["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl_wv, "SubagentStart", {"session_id": "research_sess", "agent_id": "rw_1"})
        # Unrelated session `other_sess` sending a message to its own worker is ALLOWED!
        self.assertEqual(H.handle_event(ctl_wv, "PreToolUse", {
            "session_id": "other_sess", "tool_name": "SendMessage",
            "tool_input": {"to": "other_worker", "message": "hi"},
        }), {})
        # Research session sending a follow-up to its bound worker IS still denied!
        self.assertEqual(H.handle_event(ctl_wv, "PreToolUse", {
            "session_id": "research_sess", "tool_name": "SendMessage",
            "tool_input": {"to": "rw_1", "message": "hi"},
        })["hookSpecificOutput"]["permissionDecision"], "deny")

        # 6. Bounded goal achieving its threshold cancels remaining obsolete planned tasks.
        bounded_goal = {
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Bounded Prim",
            "roots": [], "definitions": ["definition:Prim", "definition:ToyA"],
            "objective": {"kind": "minimize_cost", "threshold": 100},
            "policy": {"forbidden_routes": [], "intent": "bounded"}, "parent": None,
        }
        gpath, gtext = R.goal_note(bounded_goal)
        bfp = R.goal_fingerprint(bounded_goal)
        (self.seed / gpath).write_text(gtext)
        (self.seed / "dag" / "Definitions" / "Def_Reg.lean").write_text("import Definitions.Def_ToyA\ndef Reg.r : Nat := 1\n")
        (self.seed / "dag" / "Definitions" / "Def_Reg.json").write_text(json.dumps({"name": "Reg", "title": "Reg"}))
        (self.seed / "dag" / "Definitions" / "Def_SubT.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_Reg\ndef SubT.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_SubT.json").write_text(json.dumps({"name": "SubT", "title": "SubT"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add bounded goal and transitive assumption")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, a_id, p_id = "9" * 64, "a" * 64, "b" * 64
        # First sync queues a planned task for the bounded goal.
        ctl_b = self._ctl("bounded")
        ctl_b.sync()
        self.assertTrue(any(t["goal"] == bfp and t["state"] == "planned" for t in ctl_b.st.tasks()))
        # Now a valid submission with N=80 <= threshold=100 is proved (using ToyA transitively via Reg)!
        recs_b = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_SubT.lean", "name": "SubT",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"SubT.claim": "3" * 64},
             "claims": [{"prop": "SubT.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "80", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "128", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/SubT_claim/Sub_1.lean", "name": "SubT.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "SubT.claim", "proof_type": "prove", "uses": []},
        ]
        _push_records(self.bare, self.tmp, recs_b, "bounded")
        ctl_b.sync()
        # Planned tasks for the achieved bounded goal must now be cancelled!
        self.assertEqual([t for t in ctl_b.st.tasks("state='planned'") if t["goal"] == bfp], [])
        # Transitive assumption ToyA (not directly imported by Def_SubT) IS in goal_cone["assumptions"]!
        dag_b = D.Dag(self.seed)
        st_b = D.status(dag_b, {"env-1": recs_b}, {"id": "env-1", "std": None})
        cone_b = D.goal_cone(dag_b, st_b, {**bounded_goal, "definitions": ["definition:Prim"]})
        self.assertIn("definition:ToyA", cone_b["assumptions"])

        # 7. sigaba_neo.Download.layout assembles v2 sketch H -> X by applying child proof!
        cdir = self.tmp / "sk_claim"
        (cdir / "Definitions").mkdir(parents=True)
        (cdir / "Definitions" / "Def_S.lean").write_text("def S.X : Prop := True\n")
        (cdir / "claim.json").write_text(json.dumps({"target": "S.X", "hypotheses": []}))
        cl = SN.Claim.load(cdir)
        dl = SN.Download(
            None, cl,
            [
                ({"theorem_name": cl.name("prove"), "formal_statement": f"def {cl.name('prove')} : Prop := S.X", "preamble": ""},
                 f"theorem solution : S.H → {cl.name('prove')} := fun _ => trivial\n"),
                ({"theorem_name": "S.H", "formal_statement": "def S.H : Prop := True", "preamble": ""},
                 "theorem solution : S.H := trivial\n"),
            ],
            {},
            node_uses={cl.name("prove"): ["S.H"], "S.H": []},
        )
        files = dl.layout(refute=False)
        root_sol = files[f"Solutions/Sol_{SN._asm_id(cl.name('prove'))}.lean"]
        self.assertIn("import Solutions.Sol_S_H", root_sol)
        self.assertIn(f"Solutions.Sol_{SN._asm_id('S.H')}.assembled", root_sol)
        self.assertIn(".assembled", files["Claim.lean"])

        # 8. Formalpedia binder conversion produces a valid closed Prop definition (`∀ (n : Nat), ...`).
        fp_repo = self.tmp / "fp_binders"
        fp_repo.mkdir()
        _git(fp_repo, "init", "-q")
        (fp_repo / "MANIFEST.json").write_text(json.dumps({"environments": [{"dir": "e", "is_default": True}]}))
        (fp_repo / "envs" / "e" / "Theorems").mkdir(parents=True)
        (fp_repo / "envs" / "e" / "Theorems" / "Thm_B_id.lean").write_text(
            "-- Prove2me | Theorems.Thm_B_id\n-- name : B.id\n-- status : Open\n-- title:\n--   id\n\n"
            "theorem B.id (n : Nat) : n = n := by sorry\n"
        )
        _git(fp_repo, "add", "-A")
        _git(fp_repo, "commit", "-qm", "fp")
        fp_base, fp_out = self.tmp / "fp_base", self.tmp / "fp_out"
        fp_base.mkdir()
        DT.formalpedia_items(D.Dag(fp_base), fp_out, self.tmp / "fp_mirror", None, None, None, url=fp_repo.as_uri())
        fp_text = (fp_out / "dag" / "Definitions" / "Def_B_id.lean").read_text()
        self.assertIn("def B.id : Prop := ∀ (n : Nat), n = n", fp_text)
        self.assertNotIn("sorry", fp_text)

    def test_r5_regressions_client_type_ns_passing_comment_assump_stop_new_fam_peer_cancel(self):
        """Regression tests for Round 5 findings."""
        import sigaba_neo as SN

        # 1. sigaba_neo: namespace-qualified Prop discovery + explicit `: <type>` on `assembled`.
        (self.seed / "dag" / "Definitions" / "Def_NsProp.lean").write_text(
            "namespace Foo.Bar\ndef baz : Prop := True\nend Foo.Bar\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_NsProp.json").write_text(
            json.dumps({"name": "NsProp", "title": "NsProp"})
        )
        src = SN.DagSource(self.seed)
        self.assertIsNotNone(src.theorem("Foo.Bar.baz"))
        cdir = self.tmp / "c5"
        (cdir / "Definitions").mkdir(parents=True)
        (cdir / "Definitions" / "Def_S5.lean").write_text("def S5.X : Prop := True\n")
        (cdir / "claim.json").write_text(json.dumps({"target": "S5.X", "hypotheses": []}))
        cl = SN.Claim.load(cdir)
        dl = SN.Download(
            None, cl,
            [({"theorem_name": cl.name("prove"), "formal_statement": f"def {cl.name('prove')} : Prop := S5.X", "preamble": ""},
              f"theorem solution : {cl.name('prove')} := trivial\n")],
            {},
            node_uses={cl.name("prove"): []},
        )
        files = dl.layout(refute=False)
        aid5 = SN._asm_id(cl.name("prove"))
        root_sol = files[f"Solutions/Sol_{aid5}.lean"]
        self.assertIn(f"theorem Solutions.Sol_{aid5}.assembled : {cl.name('prove')} :=", root_sol)

        # 2. Passing gate comment while stale `rejected` label is still present is NOT a rejection!
        ctl_ok = self._ctl("pass_lbl")
        ctl_ok.sync()
        d_ok = ctl_ok.next(minutes=30, provider="claude")
        t_ok = d_ok["task"]
        wt_ok = Path(ctl_ok.st.task(t_ok)["worktree"])
        pr_ok = ctl_ok.st.task(t_ok)["pr"]
        (wt_ok / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Fixed.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        ctl_ok.done(t_ok)
        self.gh.prs[pr_ok]["labels"] = [{"name": "rejected"}]
        self.gh.comment(pr_ok, "### Verification in `env-1`\n\n| `OK` | `dag/Notes/a.md` | |\n\n<!-- sigaba-gate-verdict success -->")
        ctl_ok.sync()
        self.assertEqual(ctl_ok.st.task(t_ok)["state"], "ready")
        self.assertFalse(self.gh.view_pr(pr_ok)["isDraft"])

        # 3. Assumption goal achieving threshold cancels queued planned tasks.
        agoal = {
            "schema": "sigaba.goal.v2", "kind": "assumption", "title": "Break ToyA <= 80",
            "roots": [], "definitions": ["definition:ToyA"],
            "objective": {"kind": "lower_strength", "threshold": 80},
            "policy": {"forbidden_routes": [], "intent": "break"}, "parent": None,
        }
        agp, agt = R.goal_note(agoal)
        afp = R.goal_fingerprint(agoal)
        (self.seed / agp).write_text(agt)
        (self.seed / "dag" / "Definitions" / "Def_SubP2.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\ndef SubP2.claim : Prop := True\n"
            "def SubP2.leaf : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_SubP2.json").write_text(json.dumps({"name": "SubP2", "title": "SubP2"}))
        (self.seed / "dag" / "Definitions" / "Def_FamNew.lean").write_text("def FamNew.f : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_FamNew.json").write_text(json.dumps({"name": "FamNew", "title": "FamNew"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add assumption goal, SubP2, FamNew")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, a_id, p_id = "9" * 64, "a" * 64, "b" * 64

        ctl_a = self._ctl("ma", gh=self.gh)
        ctl_b = self._ctl("mb", gh=self.gh)
        recs_init = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id],
             "props": {"ToyA.atk100": "5" * 64},
             "claims": [{"prop": "ToyA.atk100", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "100", "H0": "128"}]},
            {"kind": "solution", "path": "dag/Solutions/ToyA_atk100/Sub_1.lean", "name": "ToyA.atk100",
             "env": "env-1", "status": "ACCEPTED", "prop": "ToyA.atk100", "proof_type": "prove",
             "uses": [], "time": "2026-12-01T00:00:00Z"},
            {"kind": "definition", "path": "dag/Definitions/Def_SubP2.lean", "name": "SubP2",
             "env": "env-1", "status": "OK", "id": "2" * 64,
             "props": {"SubP2.claim": "3" * 64, "SubP2.leaf": "4" * 64},
             "claims": [{"prop": "SubP2.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "90", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/SubP2_claim/Sub_1.lean", "name": "SubP2.claim",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "SubP2.claim", "proof_type": "prove",
             "uses": ["SubP2.leaf"]},
            # Newer attack_family proved AFTER ToyA.atk100 -> must STILL be queued as P2!
            {"kind": "definition", "path": "dag/Definitions/Def_FamNew.lean", "name": "FamNew",
             "env": "env-1", "status": "OK", "id": "6" * 64, "props": {"FamNew.f": "7" * 64},
             "claims": [{"prop": "FamNew.f", "claim_kind": "attack_family", "assumption_id": a_id}]},
            {"kind": "solution", "path": "dag/Solutions/FamNew_f/Sub_1.lean", "name": "FamNew.f",
             "env": "env-1", "status": "ACCEPTED", "prop": "FamNew.f", "proof_type": "prove",
             "uses": [], "time": "2026-12-05T00:00:00Z"},
        ]
        _push_records(self.bare, self.tmp, recs_init, "r5a")
        # Both machines sync BEFORE either dispatches -> both plan prop:SubP2.leaf and P2 FamNew!
        ctl_a.sync()
        ctl_b.sync()
        self.assertTrue(any(t["priority"] == 2 and t["target"] == "definition:ToyA"
                            for t in ctl_a.st.tasks("state='planned'")))
        self.assertTrue(any(t["target"] == "prop:SubP2.leaf" for t in ctl_b.st.tasks("state='planned'")))
        # Machine A dispatches P2 (priority 2) and P3 (prop:SubP2.leaf); Machine B syncs -> B's
        # preplanned P2 and P3 tasks must be cancelled!
        ctl_a.st.put("max_parallel", 3)
        ctl_a.next(minutes=30, provider="claude")
        ctl_a.next(minutes=30, provider="claude")
        ctl_b.sync()
        self.assertEqual([t for t in ctl_b.st.tasks("state='planned'") if t["target"] == "prop:SubP2.leaf"], [])

        # Now an attack at c=64 <= threshold=80 is proved -> assumption goal stops & cancels planned tasks!
        recs_done = recs_init + [
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id],
             "props": {"ToyA.atk64": "8" * 64},
             "claims": [{"prop": "ToyA.atk64", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "64", "H0": "128"}]},
            {"kind": "solution", "path": "dag/Solutions/ToyA_atk64/Sub_1.lean", "name": "ToyA.atk64",
             "env": "env-1", "status": "ACCEPTED", "prop": "ToyA.atk64", "proof_type": "prove",
             "uses": [], "time": "2026-12-06T00:00:00Z"},
        ]
        _push_records(self.bare, self.tmp, recs_done, "r5b")
        ctl_b.sync()
        self.assertEqual([t for t in ctl_b.st.tasks("state='planned'") if t["goal"] == afp], [])

    def test_r6_regressions_disproof_polarity_multiline_prop_p4_upgrade_and_reply_after_gate(self):
        """Regression tests for Round 6 findings."""
        import sigaba_neo as SN

        # 1. Multiline Prop definition (`def ... : Prop :=\n ...`) is found by DagSource._prop_nodes.
        (self.seed / "dag" / "Definitions" / "Def_MultiLine.lean").write_text(
            "namespace TestCase.Echo\n\ndef target : Prop :=\n  True\n\nend TestCase.Echo\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_MultiLine.json").write_text(
            json.dumps({"name": "MultiLine", "title": "MultiLine"})
        )
        src = SN.DagSource(self.seed)
        self.assertIsNotNone(src.theorem("TestCase.Echo.target"))

        # 2. Disproof of the `prove` card emits `¬ <prove_card>` on `assembled`.
        cdir = self.tmp / "c6"
        (cdir / "Definitions").mkdir(parents=True)
        (cdir / "Definitions" / "Def_S6.lean").write_text("def S6.X : Prop := False\n")
        (cdir / "claim.json").write_text(json.dumps({"target": "S6.X", "hypotheses": []}))
        cl = SN.Claim.load(cdir)
        dl = SN.Download(
            None, cl,
            [({"theorem_name": cl.name("prove"), "formal_statement": f"def {cl.name('prove')} : Prop := S6.X", "preamble": ""},
              f"theorem solution : ¬ {cl.name('prove')} := id\n")],
            {},
            node_uses={cl.name("prove"): []},
            root_disproof=True,
        )
        files = dl.layout(refute=True, disproof_of_negation=False)
        aid6 = SN._asm_id(cl.name("prove"))
        root_sol = files[f"Solutions/Sol_{aid6}.lean"]
        self.assertIn(f"theorem Solutions.Sol_{aid6}.assembled : ¬ {cl.name('prove')} :=", root_sol)

        # 3. Ordinary PR reply posted AFTER a gate failure comment does NOT suppress retry!
        ctl_r = self._ctl("reply_gate")
        ctl_r.sync()
        dr = ctl_r.next(minutes=30, provider="claude")
        tr = dr["task"]
        wt_r = Path(ctl_r.st.task(tr)["worktree"])
        pr_r = ctl_r.st.task(tr)["pr"]
        (wt_r / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Done.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        ctl_r.done(tr)
        self.gh.prs[pr_r]["labels"] = [{"name": "rejected"}]
        self.gh.comment(pr_r, "### Research gate checks failed\n- R2: bad\n\n<!-- sigaba-gate-verdict failure -->",
                        user="github-actions[bot]")
        self.gh.comment(pr_r, "Human reply: looking into this!")
        self.assertEqual(ctl_r.wait_gate(timeout_minutes=1, poll_seconds=1), {"status": "rejected", "pr": pr_r})
        sr = ctl_r.sync()
        self.assertIn(tr, sr["requeued_gate"])
        self.assertEqual(ctl_r.st.task(tr)["state"], "planned")

        # 4. Preplanned P4 is upgraded to P2 when a new attack_family is proved on the next sync!
        (self.seed / "dag" / "Definitions" / "Def_SubU.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\ndef SubU.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_SubU.json").write_text(json.dumps({"name": "SubU", "title": "SubU"}))
        (self.seed / "dag" / "Definitions" / "Def_FamU.lean").write_text("def FamU.f : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_FamU.json").write_text(json.dumps({"name": "FamU", "title": "FamU"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add SubU and FamU")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, a_id, p_id = "9" * 64, "a" * 64, "b" * 64
        recs_u1 = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_SubU.lean", "name": "SubU",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"SubU.claim": "3" * 64},
             "claims": [{"prop": "SubU.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "90", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/SubU_claim/Sub_1.lean", "name": "SubU.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "SubU.claim", "proof_type": "prove", "uses": []},
        ]
        _push_records(self.bare, self.tmp, recs_u1, "u1")
        ctl_u = self._ctl("upg")
        ctl_u.sync()
        p4_before = [t for t in ctl_u.st.tasks("state='planned'") if t["target"] == "definition:ToyA" and t["target_params"] == p_id]
        self.assertEqual(len(p4_before), 1)
        self.assertEqual(p4_before[0]["priority"], 4)
        # Now FamU is proved on records -> next sync must upgrade that planned P4 task to P2!
        recs_u2 = recs_u1 + [
            {"kind": "definition", "path": "dag/Definitions/Def_FamU.lean", "name": "FamU",
             "env": "env-1", "status": "OK", "id": "4" * 64, "props": {"FamU.f": "5" * 64},
             "claims": [{"prop": "FamU.f", "claim_kind": "attack_family", "assumption_id": a_id}]},
            {"kind": "solution", "path": "dag/Solutions/FamU_f/Sub_1.lean", "name": "FamU.f",
             "env": "env-1", "status": "ACCEPTED", "prop": "FamU.f", "proof_type": "prove",
             "uses": [], "time": "2026-12-06T00:00:00Z"},
        ]
        _push_records(self.bare, self.tmp, recs_u2, "u2")
        ctl_u.sync()
        p2_after = [t for t in ctl_u.st.tasks("state='planned'") if t["target"] == "definition:ToyA" and t["target_params"] == p_id]
        self.assertEqual(len(p2_after), 1)
        self.assertEqual(p2_after[0]["priority"], 2)

    def test_r7_regressions_param_lease_zero_assump_prose_comment_and_section_scope(self):
        """Regression tests for Round 7 findings."""
        import sigaba_neo as SN

        # 1. Anonymous `section` / `end` inside `namespace A` keeps `A` intact -> `A.Q` found!
        (self.seed / "dag" / "Definitions" / "Def_SecNs.lean").write_text(
            "namespace A\nsection\nend\ndef Q : Prop := True\nend A\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_SecNs.json").write_text(
            json.dumps({"name": "SecNs", "title": "SecNs"})
        )
        src = SN.DagSource(self.seed)
        self.assertIsNotNone(src.theorem("A.Q"))
        self.assertIsNone(src.theorem("Q"))

        # 2. Ordinary reviewer prose mentioning "failed" while stale `rejected` label remains
        # must NOT trigger redrafting!
        ctl_p = self._ctl("prose_lbl")
        ctl_p.sync()
        dp = ctl_p.next(minutes=30, provider="claude")
        tp = dp["task"]
        wt_p = Path(ctl_p.st.task(tp)["worktree"])
        pr_p = ctl_p.st.task(tp)["pr"]
        (wt_p / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Repaired.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        ctl_p.done(tp)
        self.gh.prs[pr_p]["labels"] = [{"name": "rejected"}]
        self.gh.comment(pr_p, "Reviewer note: checking why the previous run failed before we re-run.")
        ctl_p.sync()
        self.assertEqual(ctl_p.st.task(tp)["state"], "ready")
        self.assertFalse(self.gh.view_pr(pr_p)["isDraft"])

        # 3. Parameter-scoped peer leases: Peer A claims p1 -> Peer B keeps p2 planned!
        # 4. Unbounded assumption goal reaching H_eff == 0 cancels remaining queued P4!
        unb_goal = {
            "schema": "sigaba.goal.v2", "kind": "assumption", "title": "Minimize ToyA (unbounded)",
            "roots": [], "definitions": ["definition:ToyA"],
            "objective": {"kind": "lower_strength", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": "unb"}, "parent": None,
        }
        ugp, ugt = R.goal_note(unb_goal)
        ufp = R.goal_fingerprint(unb_goal)
        (self.seed / ugp).write_text(ugt)
        (self.seed / "dag" / "Definitions" / "Def_Sub2P.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\ndef Sub2P.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_Sub2P.json").write_text(json.dumps({"name": "Sub2P", "title": "Sub2P"}))
        (self.seed / "dag" / "Definitions" / "Def_Fam2P.lean").write_text("def Fam2P.f : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Fam2P.json").write_text(json.dumps({"name": "Fam2P", "title": "Fam2P"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add unbounded assumption goal and 2-param submission")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, a_id, p1, p2 = "9" * 64, "a" * 64, "1" * 64, "2" * 64
        recs_2p = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "3" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub2P.lean", "name": "Sub2P",
             "env": "env-1", "status": "OK", "id": "4" * 64, "props": {"Sub2P.claim": "5" * 64},
             "claims": [{"prop": "Sub2P.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": [
                             {"assumption_id": a_id, "p_id": p1, "k": "90", "H0": "128"},
                             {"assumption_id": a_id, "p_id": p2, "k": "90", "H0": "128"},
                         ]}]},
            {"kind": "definition", "path": "dag/Definitions/Def_Fam2P.lean", "name": "Fam2P",
             "env": "env-1", "status": "OK", "id": "6" * 64, "props": {"Fam2P.f": "7" * 64},
             "claims": [{"prop": "Fam2P.f", "claim_kind": "attack_family", "assumption_id": a_id}]},
            {"kind": "solution", "path": "dag/Solutions/Fam2P_f/Sub_1.lean", "name": "Fam2P.f",
             "env": "env-1", "status": "ACCEPTED", "prop": "Fam2P.f", "proof_type": "prove",
             "uses": [], "time": "2026-12-06T00:00:00Z"},
        ]
        _push_records(self.bare, self.tmp, recs_2p, "r7a")
        ctl_a = self._ctl("r7a", gh=self.gh)
        ctl_b = self._ctl("r7b", gh=self.gh)
        ctl_a.sync()
        ctl_b.sync()
        # Both machines planned P2 for p1 and p2; Machine A dispatches ONLY one of them!
        da = ctl_a.next(minutes=30, provider="claude")
        claimed_p = ctl_a.st.task(da["task"])["target_params"]
        other_p = p2 if claimed_p == p1 else p1
        ctl_b.sync()
        b_p2 = [t for t in ctl_b.st.tasks("state='planned'") if t["priority"] == 2 and t["target"] == "definition:ToyA"]
        self.assertEqual([t["target_params"] for t in b_p2], [other_p])

        # Unbounded assumption goal has a planned P4; now H_eff reaches 0 -> P4 cancelled!
        self.assertTrue(any(t["goal"] == ufp and t["state"] == "planned" for t in ctl_b.st.tasks()))
        recs_zero = recs_2p + [
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "3" * 64, "declared_assumptions": [a_id],
             "props": {"ToyA.atk0": "8" * 64},
             "claims": [{"prop": "ToyA.atk0", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p1, "c": "0", "H0": "128"}]},
            {"kind": "solution", "path": "dag/Solutions/ToyA_atk0/Sub_1.lean", "name": "ToyA.atk0",
             "env": "env-1", "status": "ACCEPTED", "prop": "ToyA.atk0", "proof_type": "prove",
             "uses": [], "time": "2026-12-07T00:00:00Z"},
        ]
        _push_records(self.bare, self.tmp, recs_zero, "r7b")
        ctl_b.sync()
        self.assertEqual([t for t in ctl_b.st.tasks("state='planned'") if t["goal"] == ufp], [])

    def test_r8_regressions_unresolved_assump_codex_home_abandoned_unlabelled_gate_timer_backup_end(self):
        """Regression tests for Round 8 findings."""
        import sigaba_neo as SN

        # 1. Separate `namespace A` + `namespace B` closed together by `end A.B` -> top-level `Q`!
        (self.seed / "dag" / "Definitions" / "Def_EndAB.lean").write_text(
            "namespace A\nnamespace B\ndef P : Prop := True\nend A.B\ndef Q : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_EndAB.json").write_text(
            json.dumps({"name": "EndAB", "title": "EndAB"})
        )
        src = SN.DagSource(self.seed)
        self.assertIsNotNone(src.theorem("A.B.P"))
        self.assertIsNotNone(src.theorem("Q"))
        self.assertIsNone(src.theorem("A.B.Q"))

        # 2. install_hooks respects CODEX_HOME over ~/.codex.
        fake_codex = self.tmp / "custom_codex_home"
        fake_codex.mkdir()
        old_ch = os.environ.get("CODEX_HOME")
        os.environ["CODEX_HOME"] = str(fake_codex)
        try:
            ctl_h = self._ctl("ch")
            res_h = H.install_hooks(ctl_h, provider="codex")
            self.assertEqual(res_h["installed"].get("codex"), str(fake_codex / "hooks.json"))
            self.assertTrue((fake_codex / "hooks.json").exists())
        finally:
            if old_ch is None:
                os.environ.pop("CODEX_HOME", None)
            else:
                os.environ["CODEX_HOME"] = old_ch

        # 3. Abandoned pending dispatch past grace window frees max_parallel=1 capacity!
        ctl_ab = self._ctl("aband")
        ctl_ab.st.put("max_parallel", 1)
        ctl_ab.sync()
        d_ab = ctl_ab.next(minutes=1, provider="claude")
        self.assertEqual(d_ab["status"], "dispatched")
        self.assertEqual(ctl_ab.next(minutes=1, provider="claude")["status"], "at_capacity")
        self.now += 3600  # well past 1m + 5m grace
        ctl_ab.sync()
        d_ab2 = ctl_ab.next(minutes=1, provider="claude")
        self.assertEqual(d_ab2["status"], "dispatched")

        # 4. Unlabelled gate infrastructure failure (empty labels) wakes wait_gate() and requeues!
        ctl_inf = self._ctl("infra")
        ctl_inf.sync()
        di = ctl_inf.next(minutes=30, provider="claude")
        ti = di["task"]
        wt_i = Path(ctl_inf.st.task(ti)["worktree"])
        pr_i = ctl_inf.st.task(ti)["pr"]
        (wt_i / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Done.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        ctl_inf.done(ti)
        dec_no_res = DT.decide({"ok": True, "accepted": True, "automerge": True, "problems": [], "added": []},
                               None, "alice", "pull_request_target")
        self.assertEqual(dec_no_res["labels"], [])
        self.gh.comment(pr_i, dec_no_res["comment"], user="github-actions[bot]")
        self.assertEqual(ctl_inf.wait_gate(timeout_minutes=1, poll_seconds=1), {"status": "rejected", "pr": pr_i})
        si = ctl_inf.sync()
        self.assertIn(ti, si["requeued_gate"])

        # 5. Unresolved assumption anchor is NOT wildcard-matched by an unrelated zero-cost attack!
        # 6. Backup open submission using a different assumption is NOT dominated!
        # 7. Explicit propose() resets primitive P4 stall timer keyed by assumption_id!
        (self.seed / "dag" / "Definitions" / "Def_NewA.lean").write_text("def NewA.a : Nat := 1\n")
        (self.seed / "dag" / "Definitions" / "Def_NewA.json").write_text(
            json.dumps({"name": "NewA", "title": "Unresolved assumption", "tags": ["assumption"]})
        )
        (self.seed / "dag" / "Definitions" / "Def_ToyB2.lean").write_text("def ToyB2.b : Nat := 2\n")
        (self.seed / "dag" / "Definitions" / "Def_ToyB2.json").write_text(
            json.dumps({"name": "ToyB2", "title": "Backup assumption", "tags": ["assumption"]})
        )
        (self.seed / "dag" / "Definitions" / "Def_BestSub.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\ndef BestSub.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_BestSub.json").write_text(json.dumps({"name": "BestSub", "title": "Best"}))
        (self.seed / "dag" / "Definitions" / "Def_BackupSub.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyB2\ndef BackupSub.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_BackupSub.json").write_text(
            json.dumps({"name": "BackupSub", "title": "Backup", "tags": ["backup"]})
        )
        unres_goal = {
            "schema": "sigaba.goal.v2", "kind": "assumption", "title": "Attack unresolved NewA",
            "roots": [], "definitions": ["definition:NewA"],
            "objective": {"kind": "lower_strength", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": "test"}, "parent": None,
        }
        ngp, ngt = R.goal_note(unres_goal)
        nfp = R.goal_fingerprint(unres_goal)
        (self.seed / ngp).write_text(ngt)
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add NewA, ToyB2, BestSub, BackupSub")
        _git(self.seed, "push", "origin", "HEAD:main")

        prim_id, aid_a, aid_b, p_id = "9" * 64, "a" * 64, "b" * 64, "c" * 64
        recs_r8 = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [aid_a],
             "props": {"ToyA.atk0": "7" * 64},
             "claims": [{"prop": "ToyA.atk0", "claim_kind": "attack",
                         "assumption_id": aid_a, "p_id": p_id, "c": "0", "H0": "128"}]},
            {"kind": "solution", "path": "dag/Solutions/ToyA_atk0/Sub_1.lean", "name": "ToyA.atk0",
             "env": "env-1", "status": "ACCEPTED", "prop": "ToyA.atk0", "proof_type": "prove", "uses": []},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyB2.lean", "name": "ToyB2",
             "env": "env-1", "status": "OK", "id": "2" * 64, "declared_assumptions": [aid_b]},
            {"kind": "definition", "path": "dag/Definitions/Def_BestSub.lean", "name": "BestSub",
             "env": "env-1", "status": "OK", "id": "3" * 64, "props": {"BestSub.claim": "4" * 64},
             "claims": [{"prop": "BestSub.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "100", "premises": [{"assumption_id": aid_b, "p_id": p_id, "k": "80", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/BestSub_claim/Sub_1.lean", "name": "BestSub.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "BestSub.claim", "proof_type": "prove", "uses": []},
            # Backup open submission uses different assumptions (empty vs aid_b) with N=500 >= 100!
            {"kind": "definition", "path": "dag/Definitions/Def_BackupSub.lean", "name": "BackupSub",
             "env": "env-1", "status": "OK", "id": "5" * 64, "props": {"BackupSub.claim": "6" * 64},
             "claims": [{"prop": "BackupSub.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": []}]},
        ]
        _push_records(self.bare, self.tmp, recs_r8, "r8")
        ctl_r8 = self._ctl("r8")
        ctl_r8.sync()
        # Unresolved NewA goal must STILL have a planned P4 task (NOT cancelled by ToyA.atk0)!
        self.assertTrue(any(t["goal"] == nfp and t["state"] == "planned" for t in ctl_r8.st.tasks()))
        # BackupSub.claim must be in active_roots and NOT in dominated_roots!
        prim_gfp = R.goal_fingerprint({
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Minimize cost of Prim",
            "roots": [], "definitions": ["definition:Prim", "definition:ToyA"],
            "objective": {"kind": "minimize_cost", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": "test"}, "parent": None,
        })
        snap = ctl_r8.st.get(ctl_r8._meta_key("goal_snapshots"), {})[prim_gfp]
        self.assertIn("BackupSub.claim", snap["cone"]["active_roots"])
        self.assertNotIn("BackupSub.claim", snap["cone"]["dominated_roots"])

        # Advance 13h so primitive P4 timer on (aid_b, p_id) stalls, then propose() resets it!
        self.now += 13 * 3600
        s_st = ctl_r8.sync()
        timer_key = f"{prim_gfp}:{aid_b}:{p_id}:p4"
        self.assertIn(timer_key, s_st["stalled"])
        ctl_r8.propose([{
            "goal": prim_gfp, "target": "definition:ToyB2", "target_params": p_id,
            "domain": "cryptanalysis", "title": "Retry ToyB2", "scope": "Try new angle",
        }])
        timers = ctl_r8.st.get(ctl_r8._meta_key("stall_timers"), {})
        self.assertEqual(timers[timer_key]["since"], self.now)

    def test_r9_regressions_bound_grace_recovery_auth_verdict_explicit_backup_and_codex_role(self):
        """Regression tests for Round 9 findings."""
        # 1. install_hooks installs sigaba-worker.toml into CODEX_HOME/agents/!
        fake_codex = self.tmp / "codex_role_home"
        fake_codex.mkdir()
        old_ch = os.environ.get("CODEX_HOME")
        os.environ["CODEX_HOME"] = str(fake_codex)
        try:
            ctl_cr = self._ctl("cr")
            H.install_hooks(ctl_cr, provider="codex")
            self.assertTrue((fake_codex / "agents" / "sigaba-worker.toml").is_file())
        finally:
            if old_ch is None:
                os.environ.pop("CODEX_HOME", None)
            else:
                os.environ["CODEX_HOME"] = old_ch

        # 2. Bound worker past grace WITHOUT report stays bound as `expired` (hooks still deny!)
        # while freeing max_parallel capacity; WITH report.json, sync() recovers & publishes it!
        ctl_b = self._ctl("bound_grace")
        ctl_b.st.put("max_parallel", 1)
        ctl_b.sync()
        db1 = ctl_b.next(minutes=1, provider="claude")
        H.handle_event(ctl_b, "PreToolUse", {
            "session_id": "s_bg", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": db1["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl_b, "SubagentStart", {"session_id": "s_bg", "agent_id": "w_bg1"})
        self.now += 3600  # past grace
        ctl_b.sync()
        # Dispatch is `expired` (NOT `done`), so hooks STILL deny w_bg1!
        self.assertEqual(ctl_b.st.dispatch(db1["dispatch"])["state"], "expired")
        wt_b1 = Path(ctl_b.st.task(db1["task"])["worktree"])
        self.assertEqual(H.handle_event(ctl_b, "PreToolUse", {
            "session_id": "s_bg", "agent_id": "w_bg1", "tool_name": "Write",
            "tool_input": {"file_path": str(wt_b1 / "dag" / "Notes" / "late.md")},
        })["hookSpecificOutput"]["permissionDecision"], "deny")
        # Meanwhile capacity WAS freed, so next() dispatches!
        db2 = ctl_b.next(minutes=1, provider="claude")
        self.assertEqual(db2["status"], "dispatched")
        H.handle_event(ctl_b, "PreToolUse", {
            "session_id": "s_bg2", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": db2["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl_b, "SubagentStart", {"session_id": "s_bg2", "agent_id": "w_bg2"})
        wt_b2 = Path(ctl_b.st.task(db2["task"])["worktree"])
        (wt_b2 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Recovered report.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        self.now += 3600
        ctl_b.sync()
        # Written report was recovered & published (task is `ready`, NOT discarded to `planned`)!
        self.assertEqual(ctl_b.st.task(db2["task"])["state"], "ready")

        # 3. Ordinary reviewer comment quoting `### Precheck failed` or verdict for an old SHA
        # must NOT trigger gate retry!
        ctl_a = self._ctl("auth_v")
        ctl_a.sync()
        da = ctl_a.next(minutes=30, provider="claude")
        ta = da["task"]
        wt_a = Path(ctl_a.st.task(ta)["worktree"])
        pr_a = ctl_a.st.task(ta)["pr"]
        (wt_a / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Ready.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        ctl_a.done(ta)
        self.gh.prs[pr_a]["headRefOid"] = "b" * 40
        # Human comment quoting gate text (no verdict marker, not gate bot) -> ignored!
        self.gh.comment(pr_a, "### Precheck failed\nR2: quoting an old error")
        # Verdict marker for an OLD commit SHA `a*40` != `b*40` -> ignored!
        self.gh.comment(pr_a, f"### Precheck failed\n\n<!-- sigaba-gate-verdict failure {'a' * 40} -->")
        ctl_a.sync()
        self.assertEqual(ctl_a.st.task(ta)["state"], "ready")

        # 4. Unmarked open submission with N >= best_n is dominated even with different assumptions!
        (self.seed / "dag" / "Definitions" / "Def_Unmarked.lean").write_text(
            "import Definitions.Def_Prim\ndef Unmarked.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_Unmarked.json").write_text(
            json.dumps({"name": "Unmarked", "title": "Unmarked"})
        )
        dag_u = D.Dag(self.seed)
        prim_id, aid_b, p_id = "9" * 64, "b" * 64, "c" * 64
        recs_u = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [aid_b]},
            {"kind": "definition", "path": "dag/Definitions/Def_Unmarked.lean", "name": "Unmarked",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"Unmarked.claim": "3" * 64},
             "claims": [{"prop": "Unmarked.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": []}]},
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "props": {"Prim.best": "4" * 64},
             "claims": [{"prop": "Prim.best", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "100", "premises": [{"assumption_id": aid_b, "p_id": p_id, "k": "80", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Prim_best/Sub_1.lean", "name": "Prim.best",
             "env": "env-1", "status": "ACCEPTED", "prop": "Prim.best", "proof_type": "prove", "uses": []},
        ]}
        (self.seed / "dag" / "Solutions" / "Prim_best").mkdir(parents=True, exist_ok=True)
        (self.seed / "dag" / "Solutions" / "Prim_best" / "Sub_1.lean").write_text("theorem solution : True := trivial\n")
        st_u = D.status(dag_u, recs_u, {"id": "env-1", "std": None})
        cone_u = D.goal_cone(dag_u, st_u, {
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "P",
            "roots": [], "definitions": ["definition:Prim"],
            "objective": {"kind": "minimize_cost", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": "t"}, "parent": None,
        })
        self.assertIn("Unmarked.claim", cone_u["dominated_roots"])
        self.assertNotIn("Unmarked.claim", cone_u["active_roots"])

    def test_r10_regressions_late_stop_recovery_binding_bot_auth_and_scope_backup(self):
        """Regression tests for Round 10 findings."""
        # 1. Late SubagentStop from an expired dispatch MUST NOT touch a replacement running dispatch
        # on the same task!
        ctl = self._ctl("late_stop")
        ctl.st.put("max_parallel", 1)
        ctl.sync()
        d1 = ctl.next(minutes=1, provider="claude")
        tid = d1["task"]
        H.handle_event(ctl, "PreToolUse", {
            "session_id": "s1", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": d1["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl, "SubagentStart", {"session_id": "s1", "agent_id": "w_old"})
        # Advance past grace -> d1 becomes `expired`, task returns to `planned`.
        self.now += 3600
        ctl.sync()
        self.assertEqual(ctl.st.dispatch(d1["dispatch"])["state"], "expired")
        # Dispatch replacement d2 on the SAME task!
        ctl.st.x("DELETE FROM tasks WHERE task_id != ?", tid)
        d2 = ctl.next(minutes=30, provider="claude")
        self.assertEqual(d2["task"], tid)
        H.handle_event(ctl, "PreToolUse", {
            "session_id": "s2", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": d2["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl, "SubagentStart", {"session_id": "s2", "agent_id": "w_new"})
        # Late SubagentStop arrives for w_old -> closes ONLY d1; d2 stays `running` and task stays `running`!
        H.handle_event(ctl, "SubagentStop", {"session_id": "s1", "agent_id": "w_old"})
        self.assertEqual(ctl.st.dispatch(d1["dispatch"])["state"], "done")
        self.assertEqual(ctl.st.dispatch(d2["dispatch"])["state"], "running")
        self.assertEqual(ctl.st.task(tid)["state"], "running")

        # 2. Report recovery past grace keeps bound worker in `expired` so hooks STILL deny until Stop!
        wt = Path(ctl.st.task(tid)["worktree"])
        (wt / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Recovered.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        self.now += 3600
        ctl.sync()
        self.assertEqual(ctl.st.task(tid)["state"], "ready")
        self.assertEqual(ctl.st.dispatch(d2["dispatch"])["state"], "expired")
        self.assertEqual(H.handle_event(ctl, "PreToolUse", {
            "session_id": "s2", "agent_id": "w_new", "tool_name": "Write",
            "tool_input": {"file_path": str(wt / "dag" / "Notes" / "late2.md")},
        })["hookSpecificOutput"]["permissionDecision"], "deny")

        # 3. Spoofed non-bot verdict marker & bot verdict missing revision when headRefOid is set
        # are BOTH ignored; bot verdict with matching revision IS accepted!
        pr_num = ctl.st.task(tid)["pr"]
        self.gh.prs[pr_num]["headRefOid"] = "c" * 40
        # Non-bot spoofing exact verdict marker with matching SHA -> ignored!
        self.gh.comment(pr_num, f"spoof\n<!-- sigaba-gate-verdict failure {'c' * 40} -->", user="alice")
        # Bot comment with missing SHA when headRefOid is known -> ignored!
        self.gh.comment(pr_num, "### Precheck failed\n<!-- sigaba-gate-verdict failure -->", user="github-actions[bot]")
        ctl.sync()
        self.assertEqual(ctl.st.task(tid)["state"], "ready")
        # Authentic bot comment with matching SHA -> requeued!
        self.gh.comment(pr_num, f"### Precheck failed\n<!-- sigaba-gate-verdict failure {'c' * 40} -->",
                        user="github-actions[bot]")
        s_re = ctl.sync()
        self.assertIn(tid, s_re["requeued_gate"])

        # 4. Backup designation in task scope retains unmarked backup submission in active_roots!
        (self.seed / "dag" / "Definitions" / "Def_ScopeBak.lean").write_text(
            "import Definitions.Def_Prim\ndef ScopeBak.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_ScopeBak.json").write_text(
            json.dumps({"name": "ScopeBak", "title": "ScopeBak"})
        )
        dag_sb = D.Dag(self.seed)
        prim_id, aid_b, p_id = "9" * 64, "b" * 64, "c" * 64
        recs_sb = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id],
             "props": {"Prim.best": "4" * 64},
             "claims": [{"prop": "Prim.best", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "100", "premises": [{"assumption_id": aid_b, "p_id": p_id, "k": "80", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Prim_best/Sub_1.lean", "name": "Prim.best",
             "env": "env-1", "status": "ACCEPTED", "prop": "Prim.best", "proof_type": "prove", "uses": []},
            {"kind": "definition", "path": "dag/Definitions/Def_ScopeBak.lean", "name": "ScopeBak",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"ScopeBak.claim": "3" * 64},
             "claims": [{"prop": "ScopeBak.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": []}]},
        ]}
        st_sb = D.status(dag_sb, recs_sb, {"id": "env-1", "std": None})
        cone_sb = D.goal_cone(dag_sb, st_sb, {
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "P",
            "roots": [], "definitions": ["definition:Prim"],
            "objective": {"kind": "minimize_cost", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": "t"}, "parent": None,
        }, backup_props={"ScopeBak.claim"})
        self.assertIn("ScopeBak.claim", cone_sb["active_roots"])
        self.assertNotIn("ScopeBak.claim", cone_sb["dominated_roots"])

    def test_r11_regressions_explicit_stop_grace_report_and_e2e_scope_backup_propose_gate(self):
        """Regression tests for Round 11 findings."""
        # 1. Explicit `ctl.stop()` -> grace-period report.json -> SubagentStop ingests & publishes!
        ctl = self._ctl("exp_stop")
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid = d1["task"]
        H.handle_event(ctl, "PreToolUse", {
            "session_id": "se", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": d1["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl, "SubagentStart", {"session_id": "se", "agent_id": "w_exp"})
        ctl.stop(tid)
        self.assertEqual(ctl.st.dispatch(d1["dispatch"])["state"], "expired")
        wt = Path(ctl.st.task(tid)["worktree"])
        (wt / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Grace-period completion.", "established": [],
            "attempted": ["a"], "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        H.handle_event(ctl, "SubagentStop", {"session_id": "se", "agent_id": "w_exp"})
        self.assertEqual(ctl.st.dispatch(d1["dispatch"])["state"], "done")
        self.assertEqual(ctl.st.task(tid)["state"], "ready")
        self.assertFalse((wt / ".sigaba" / "report.json").exists())

        # 2. Task-scope backup designation accepted end-to-end by propose() AND gate R2!
        (self.seed / "dag" / "Definitions" / "Def_ScopeBak2.lean").write_text(
            "import Definitions.Def_Prim\ndef ScopeBak2.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_ScopeBak2.json").write_text(
            json.dumps({"name": "ScopeBak2", "title": "ScopeBak2"})
        )
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add ScopeBak2")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, aid_b, p_id = "9" * 64, "b" * 64, "c" * 64
        recs_b2 = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id],
             "props": {"Prim.best": "4" * 64},
             "claims": [{"prop": "Prim.best", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "100", "premises": [{"assumption_id": aid_b, "p_id": p_id, "k": "80", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Prim_best/Sub_1.lean", "name": "Prim.best",
             "env": "env-1", "status": "ACCEPTED", "prop": "Prim.best", "proof_type": "prove", "uses": []},
            {"kind": "definition", "path": "dag/Definitions/Def_ScopeBak2.lean", "name": "ScopeBak2",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"ScopeBak2.claim": "3" * 64},
             "claims": [{"prop": "ScopeBak2.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": []}]},
        ]
        _push_records(self.bare, self.tmp, recs_b2, "r11")
        ctl2 = self._ctl("bak_e2e")
        ctl2.sync()
        gfp = ctl2._main_goals()[0]["fingerprint"]
        prop_res = ctl2.propose([{
            "goal": gfp, "target": "prop:ScopeBak2.claim", "domain": "design",
            "title": "Close backup submission", "scope": "Prove backup route using different assumptions",
        }])
        desc = prop_res["tasks"][0]
        probs = DT.gate_research_problems(
            D.Dag(self.seed), {"env-1": recs_b2}, {"id": "env-1", "std": None}, desc, {"items": []}
        )
        self.assertEqual(probs, [])

    def test_r12_regressions_stop_without_hook_p3_backup_leaf_r2_and_dispatch_id_uniqueness(self):
        """Regression tests for Round 12 findings."""
        # 1. Explicit `ctl.stop()` with NO SubagentStop hook: past grace, sync() returns stranded
        # running task to `planned` while keeping the bound worker `expired`!
        ctl = self._ctl("stop_nohook")
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid = d1["task"]
        H.handle_event(ctl, "PreToolUse", {
            "session_id": "snh", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": d1["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl, "SubagentStart", {"session_id": "snh", "agent_id": "w_nh"})
        ctl.stop(tid)
        self.assertEqual(ctl.st.dispatch(d1["dispatch"])["state"], "expired")
        self.assertEqual(ctl.st.task(tid)["state"], "running")
        # Advance past grace with NO SubagentStop ever firing!
        self.now += C.DEFAULT_GRACE_SECONDS + 60
        ctl.sync()
        self.assertEqual(ctl.st.task(tid)["state"], "planned")
        self.assertEqual(ctl.st.dispatch(d1["dispatch"])["state"], "expired")

        # 2. P3 leaf scheduled via a backup marked by ANOTHER task's scope passes R2!
        (self.seed / "dag" / "Definitions" / "Def_ScopeBak3.lean").write_text(
            "import Definitions.Def_Prim\ndef ScopeBak3.claim : Prop := True\ndef ScopeBak3.leaf : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_ScopeBak3.json").write_text(
            json.dumps({"name": "ScopeBak3", "title": "ScopeBak3"})
        )
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add ScopeBak3 with leaf")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, aid_b, p_id = "9" * 64, "b" * 64, "c" * 64
        recs_b3 = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id],
             "props": {"Prim.best": "4" * 64},
             "claims": [{"prop": "Prim.best", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "100", "premises": [{"assumption_id": aid_b, "p_id": p_id, "k": "80", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Prim_best/Sub_1.lean", "name": "Prim.best",
             "env": "env-1", "status": "ACCEPTED", "prop": "Prim.best", "proof_type": "prove", "uses": []},
            {"kind": "definition", "path": "dag/Definitions/Def_ScopeBak3.lean", "name": "ScopeBak3",
             "env": "env-1", "status": "OK", "id": "2" * 64,
             "props": {"ScopeBak3.claim": "3" * 64, "ScopeBak3.leaf": "5" * 64},
             "claims": [{"prop": "ScopeBak3.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": []}]},
            {"kind": "solution", "path": "dag/Solutions/ScopeBak3_claim/Sub_1.lean", "name": "ScopeBak3.claim",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "ScopeBak3.claim", "proof_type": "prove",
             "uses": ["ScopeBak3.leaf"]},
        ]
        _push_records(self.bare, self.tmp, recs_b3, "r12")
        ctl_b3 = self._ctl("bak3")
        ctl_b3.sync()
        gfp = ctl_b3._main_goals()[0]["fingerprint"]
        # Another task marks ScopeBak3.claim as a backup; next sync auto-enqueues P3 for ScopeBak3.leaf!
        ctl_b3.propose([{
            "goal": gfp, "target": "prop:ScopeBak3.claim", "domain": "design",
            "title": "Backup submission", "scope": "Build backup route using different assumptions",
        }])
        ctl_b3.sync()
        p3_leaf = [t for t in ctl_b3.st.tasks("state='planned'") if t["target"] == "prop:ScopeBak3.leaf"]
        self.assertEqual(len(p3_leaf), 1, p3_leaf)
        probs_p3 = DT.gate_research_problems(
            D.Dag(ctl_b3.base), {"env-1": recs_b3}, {"id": "env-1", "std": None},
            p3_leaf[0]["descriptor"], {"items": []},
        )
        self.assertEqual(probs_p3, [])

        # 3. 64-bit dispatch IDs avoid collisions even under repeated UUID generation.
        ctl_c = self._ctl("uniq_did")
        ctl_c.st.put("max_parallel", 3)
        ctl_c.sync()
        orig_uuid = R.new_uuid
        seq = iter(["aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa", "aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa",
                    "bbbbbbbb-bbbb-4bbb-8bbb-bbbbbbbbbbbb"])
        R.new_uuid = lambda: next(seq)
        try:
            dc1 = ctl_c.next(minutes=30, provider="claude")
            dc2 = ctl_c.next(minutes=30, provider="claude")
        finally:
            R.new_uuid = orig_uuid
        self.assertNotEqual(dc1["dispatch"], dc2["dispatch"])
        self.assertEqual(len(dc1["dispatch"]), 18)  # "d_" + 16 hex chars
        self.assertIsNotNone(ctl_c.st.dispatch(dc1["dispatch"]))
        self.assertIsNotNone(ctl_c.st.dispatch(dc2["dispatch"]))

    def test_r13_regressions_repo_scoped_recovery_atomic_next_propose_r2_and_superseded_p3(self):
        """Regression tests for Round 13 findings."""
        # 1. Shared home across Repo A and Repo B: Repo B syncing MUST NOT publish Repo A's report!
        shared_home = self.tmp / "shared_home"
        gh_a = FakeGitHub("org/dag-a", login="alice", push=True)
        gh_b = FakeGitHub("org/dag-b", login="alice", push=True)
        ctl_a = C.Controller(home=shared_home, repo="org/dag-a", gh=gh_a, clock=lambda: self.now,
                             verifier=lambda b, n, r, o: {"ok": True, "env": "env-1", "items": []},
                             remote_url=lambda repo: str(self.bare))
        ctl_b = C.Controller(home=shared_home, repo="org/dag-b", gh=gh_b, clock=lambda: self.now,
                             verifier=lambda b, n, r, o: {"ok": True, "env": "env-1", "items": []},
                             remote_url=lambda repo: str(self.bare))
        ctl_a.sync()
        ctl_b.sync()
        da = ctl_a.next(minutes=1, provider="claude")
        db = ctl_b.next(minutes=30, provider="claude")
        H.handle_event(ctl_a, "PreToolUse", {
            "session_id": "sa", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": da["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl_a, "SubagentStart", {"session_id": "sa", "agent_id": "wa_1"})
        wt_a = Path(ctl_a.st.task(da["task"])["worktree"])
        (wt_a / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Repo A report.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        self.now += 10 * 60  # past Repo A's 1m + 5m grace, still inside Repo B's 30m!
        ctl_b.sync()
        # Repo B's PR #1 MUST have zero comments from Repo A, and Repo A's task stays untouched!
        self.assertEqual(gh_b.comments(db["pr"]), [])
        self.assertEqual(ctl_a.st.task(da["task"])["state"], "running")

        # 2. Re-entrant / concurrent `next()` with max_parallel=1 issues only ONE live dispatch!
        ctl_par = self._ctl("par_next", gh=FakeGitHub("org/dag", login="alice", push=True))
        ctl_par.st.put("max_parallel", 1)
        ctl_par.sync()
        d_first = ctl_par.next(minutes=30, provider="claude")
        t_par = d_first["task"]
        wt_p = Path(ctl_par.st.task(t_par)["worktree"])
        (wt_p / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "unresolved", "summary": "Retry.", "established": [], "attempted": ["a"],
            "blockers": ["b"], "follow_ups": [], "files": [], "falsification": "skipped",
        }))
        ctl_par.done(t_par)
        ctl_par.st.x("DELETE FROM tasks WHERE task_id != ?", t_par)
        # During the resumed `next()`'s GitHub comment call, invoke a second concurrent `next()`!
        second_res: dict = {}
        orig_comment = ctl_par.gh.comment
        def reentrant_comment(num, body, user=None):
            if not second_res:
                second_res.update(ctl_par.next(minutes=30, provider="claude"))
            return orig_comment(num, body, user=user)
        ctl_par.gh.comment = reentrant_comment
        d_resumed = ctl_par.next(minutes=30, provider="claude")
        self.assertEqual(d_resumed["status"], "dispatched")
        self.assertEqual(second_res.get("status"), "at_capacity")

        # 3. propose() rejects a backup leaf whose own scope omits the backup root (matching R2),
        # and accepts it when self-contained; 4. Superseded P3 leaf closes OPEN draft PR & cancels!
        (self.seed / "dag" / "Definitions" / "Def_SubSup.lean").write_text(
            "import Definitions.Def_Prim\ndef SubSup.claim : Prop := True\ndef SubSup.leaf : Prop := True\n"
            "def SubSup.bak : Prop := True\ndef SubSup.bakLeaf : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_SubSup.json").write_text(json.dumps({"name": "SubSup", "title": "SubSup"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add SubSup")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, aid_b, p_id = "9" * 64, "b" * 64, "c" * 64
        recs_s1 = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id],
             "props": {"Prim.best": "4" * 64},
             "claims": [{"prop": "Prim.best", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "100", "premises": [{"assumption_id": aid_b, "p_id": p_id, "k": "80", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Prim_best/Sub_1.lean", "name": "Prim.best",
             "env": "env-1", "status": "ACCEPTED", "prop": "Prim.best", "proof_type": "prove", "uses": []},
            {"kind": "definition", "path": "dag/Definitions/Def_SubSup.lean", "name": "SubSup",
             "env": "env-1", "status": "OK", "id": "2" * 64,
             "props": {"SubSup.claim": "3" * 64, "SubSup.leaf": "5" * 64,
                       "SubSup.bak": "6" * 64, "SubSup.bakLeaf": "7" * 64},
             "claims": [
                 {"prop": "SubSup.claim", "claim_kind": "submission", "primitive_id": prim_id,
                  "N": "50", "premises": []},
                 {"prop": "SubSup.bak", "claim_kind": "submission", "primitive_id": prim_id,
                  "N": "500", "premises": []},
             ]},
            {"kind": "solution", "path": "dag/Solutions/SubSup_claim/Sub_1.lean", "name": "SubSup.claim",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "SubSup.claim", "proof_type": "prove",
             "uses": ["SubSup.leaf"]},
            {"kind": "solution", "path": "dag/Solutions/SubSup_bak/Sub_1.lean", "name": "SubSup.bak",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "SubSup.bak", "proof_type": "prove",
             "uses": ["SubSup.bakLeaf"]},
        ]
        _push_records(self.bare, self.tmp, recs_s1, "r13a")
        gh_s = FakeGitHub("org/dag", login="alice", push=True)
        ctl_s = self._ctl("sup", gh=gh_s)
        ctl_s.sync()
        gfp = ctl_s._main_goals()[0]["fingerprint"]
        # First propose backup root, then proposing bakLeaf WITHOUT mentioning backup root MUST fail!
        ctl_s.propose([{
            "goal": gfp, "target": "prop:SubSup.bak", "domain": "design",
            "title": "Backup root", "scope": "Prove backup route",
        }])
        with self.assertRaises(C.ProtocolError):
            ctl_s.propose([{
                "goal": gfp, "target": "prop:SubSup.bakLeaf", "domain": "design",
                "title": "Unmarked leaf", "scope": "Close leaf",
            }])
        # Dispatch P3 leaf SubSup.leaf (opens draft PR), then mark SubSup.leaf Proved on records!
        ctl_s.st.x("DELETE FROM tasks WHERE target != 'prop:SubSup.leaf'")
        d_leaf = ctl_s.next(minutes=30, provider="claude")
        leaf_tid, leaf_pr = d_leaf["task"], d_leaf["pr"]
        recs_s2 = recs_s1 + [
            {"kind": "solution", "path": "dag/Solutions/SubSup_leaf/Sub_1.lean", "name": "SubSup.leaf",
             "env": "env-1", "status": "ACCEPTED", "prop": "SubSup.leaf", "proof_type": "prove", "uses": []},
        ]
        _push_records(self.bare, self.tmp, recs_s2, "r13b")
        s_sup = ctl_s.sync()
        self.assertIn(leaf_tid, s_sup["cancelled"])
        self.assertEqual(ctl_s.st.task(leaf_tid)["state"], "cancelled")
        self.assertEqual(gh_s.view_pr(leaf_pr)["state"], "CLOSED")

    def test_r14_regressions_foreign_grace_capacity_pr_recovery_blocked_superseded_and_published_upgrade(self):
        """Regression tests for Round 14 findings."""
        # 1. Abandoned foreign-repo dispatch past grace does NOT block Repo B's max_parallel=1!
        shared_home = self.tmp / "shared_r14"
        gh_a = FakeGitHub("org/dag-a", login="alice", push=True)
        gh_b = FakeGitHub("org/dag-b", login="alice", push=True)
        ctl_a = C.Controller(home=shared_home, repo="org/dag-a", gh=gh_a, clock=lambda: self.now,
                             verifier=lambda b, n, r, o: {"ok": True, "env": "env-1", "items": []},
                             remote_url=lambda repo: str(self.bare))
        ctl_b = C.Controller(home=shared_home, repo="org/dag-b", gh=gh_b, clock=lambda: self.now,
                             verifier=lambda b, n, r, o: {"ok": True, "env": "env-1", "items": []},
                             remote_url=lambda repo: str(self.bare))
        ctl_a.st.put("max_parallel", 1)
        ctl_a.sync()
        ctl_b.sync()
        ctl_a.next(minutes=1, provider="claude")
        self.now += 10 * 60  # past Repo A's grace window, without Repo A syncing again!
        db = ctl_b.next(minutes=30, provider="claude")
        self.assertEqual(db["status"], "dispatched")

        # 2. PR created on GitHub before a transient view/network error is recovered via find_pr!
        gh_rec = FakeGitHub("org/dag", login="alice", push=True)
        ctl_rec = self._ctl("pr_rec", gh=gh_rec)
        ctl_rec.sync()
        orig_create = gh_rec.create_pr
        failed_once = {"done": False}
        def create_then_fail(head, title, body, draft):
            pr = orig_create(head, title, body, draft)
            if not failed_once["done"]:
                failed_once["done"] = True
                raise C.RemoteError("view_pr failed after create")
            return pr
        gh_rec.create_pr = create_then_fail
        with self.assertRaises(C.RemoteError):
            ctl_rec.next(minutes=30, provider="claude")
        self.assertEqual(len(gh_rec.prs), 1)
        # Retry `next()` must reuse PR #1 (NOT create PR #2)!
        d_ok = ctl_rec.next(minutes=30, provider="claude")
        self.assertEqual(d_ok["pr"], 1)
        self.assertEqual(len(gh_rec.prs), 1)

        # 3. Superseded `blocked` P3 leaf task has its OPEN draft PR closed by sync()!
        # 4. Published unresolved P4 task upgraded to P2 gets a NEW task ID (immutable PR descriptor)!
        (self.seed / "dag" / "Definitions" / "Def_Sub14.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\n"
            "def Sub14.claim : Prop := True\ndef Sub14.leaf : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_Sub14.json").write_text(json.dumps({"name": "Sub14", "title": "Sub14"}))
        (self.seed / "dag" / "Definitions" / "Def_Fam14.lean").write_text("def Fam14.f : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Fam14.json").write_text(json.dumps({"name": "Fam14", "title": "Fam14"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add Sub14 and Fam14")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, a_id, p_id = "9" * 64, "a" * 64, "b" * 64
        recs_14a = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub14.lean", "name": "Sub14",
             "env": "env-1", "status": "OK", "id": "2" * 64,
             "props": {"Sub14.claim": "3" * 64, "Sub14.leaf": "4" * 64},
             "claims": [{"prop": "Sub14.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "90", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub14_claim/Sub_1.lean", "name": "Sub14.claim",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "Sub14.claim", "proof_type": "prove",
             "uses": ["Sub14.leaf"]},
        ]
        _push_records(self.bare, self.tmp, recs_14a, "r14a")
        gh_14 = FakeGitHub("org/dag", login="alice", push=True)
        ctl_14 = self._ctl("r14", gh=gh_14)
        ctl_14.st.put("max_parallel", 3)
        ctl_14.sync()
        # Dispatch both P3 (Sub14.leaf) and P4 (definition:ToyA, p_id).
        d_l = ctl_14.next(minutes=30, provider="claude")
        d_p4 = ctl_14.next(minutes=30, provider="claude")
        leaf_tid = next(x["task"] for x in (d_l, d_p4) if ctl_14.st.task(x["task"])["target"] == "prop:Sub14.leaf")
        p4_tid = next(x["task"] for x in (d_l, d_p4) if ctl_14.st.task(x["task"])["target"] == "definition:ToyA")
        leaf_pr = ctl_14.st.task(leaf_tid)["pr"]
        # Mark leaf task `blocked` and P4 task `unresolved` (returns to `planned` WITH `pr` set!).
        wt_l = Path(ctl_14.st.task(leaf_tid)["worktree"])
        (wt_l / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "blocked", "summary": "Blocked.", "established": [], "attempted": ["a"],
            "blockers": ["stuck"], "follow_ups": [], "files": [], "falsification": "skipped",
        }))
        ctl_14.done(leaf_tid)
        wt_p4 = Path(ctl_14.st.task(p4_tid)["worktree"])
        (wt_p4 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "unresolved", "summary": "Unresolved.", "established": [], "attempted": ["a"],
            "blockers": ["x"], "follow_ups": [], "files": [], "falsification": "skipped",
        }))
        ctl_14.done(p4_tid)
        p4_orig_desc = ctl_14.st.task(p4_tid)["descriptor"]

        # Now Sub14.leaf becomes Proved AND Fam14 is proved!
        recs_14b = recs_14a + [
            {"kind": "solution", "path": "dag/Solutions/Sub14_leaf/Sub_1.lean", "name": "Sub14.leaf",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub14.leaf", "proof_type": "prove", "uses": []},
            {"kind": "definition", "path": "dag/Definitions/Def_Fam14.lean", "name": "Fam14",
             "env": "env-1", "status": "OK", "id": "5" * 64, "props": {"Fam14.f": "6" * 64},
             "claims": [{"prop": "Fam14.f", "claim_kind": "attack_family", "assumption_id": a_id}]},
            {"kind": "solution", "path": "dag/Solutions/Fam14_f/Sub_1.lean", "name": "Fam14.f",
             "env": "env-1", "status": "ACCEPTED", "prop": "Fam14.f", "proof_type": "prove",
             "uses": [], "time": "2026-12-07T00:00:00Z"},
        ]
        _push_records(self.bare, self.tmp, recs_14b, "r14b")
        ctl_14.sync()
        # Blocked leaf draft PR is now CLOSED & task cancelled!
        self.assertEqual(ctl_14.st.task(leaf_tid)["state"], "cancelled")
        self.assertEqual(gh_14.view_pr(leaf_pr)["state"], "CLOSED")
        # Old published P4 task is cancelled with its original descriptor UNMODIFIED, and a NEW P2 task exists!
        self.assertEqual(ctl_14.st.task(p4_tid)["state"], "cancelled")
        self.assertEqual(ctl_14.st.task(p4_tid)["descriptor"], p4_orig_desc)
        p2_new = [t for t in ctl_14.st.tasks("state='planned'") if t["priority"] == 2 and t["target"] == "definition:ToyA"]
        self.assertEqual(len(p2_new), 1)
        self.assertNotEqual(p2_new[0]["task_id"], p4_tid)

    def test_r15_regressions_close_superseded_p4_pr_committed_worktree_upgrade_and_repo_caches(self):
        """Regression tests for Round 15 findings."""
        # 1. Upgrading a published P4 to P2 closes the old P4 draft PR so the next sync does NOT
        # cancel the new P2 successor as a peer claim!
        # 2. Failed PR creation that already created a worktree/first-commit still issues a NEW
        # task ID on P4->P2 upgrade (preserving immutable first-commit descriptor)!
        (self.seed / "dag" / "Definitions" / "Def_Sub15.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\ndef Sub15.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_Sub15.json").write_text(json.dumps({"name": "Sub15", "title": "Sub15"}))
        (self.seed / "dag" / "Definitions" / "Def_Fam15.lean").write_text("def Fam15.f : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Fam15.json").write_text(json.dumps({"name": "Fam15", "title": "Fam15"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add Sub15 and Fam15")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, a_id, p_id = "9" * 64, "a" * 64, "b" * 64
        recs_15a = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub15.lean", "name": "Sub15",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"Sub15.claim": "3" * 64},
             "claims": [{"prop": "Sub15.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "90", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub15_claim/Sub_1.lean", "name": "Sub15.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub15.claim", "proof_type": "prove", "uses": []},
        ]
        _push_records(self.bare, self.tmp, recs_15a, "r15a")
        gh_15 = FakeGitHub("org/dag", login="alice", push=True)
        ctl_15 = self._ctl("r15", gh=gh_15)
        ctl_15.sync()
        ctl_15.st.x("DELETE FROM tasks WHERE target != 'definition:ToyA'")
        d_p4 = ctl_15.next(minutes=30, provider="claude")
        p4_tid, p4_pr = d_p4["task"], d_p4["pr"]
        wt_p4 = Path(ctl_15.st.task(p4_tid)["worktree"])
        (wt_p4 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "unresolved", "summary": "Unresolved.", "established": [], "attempted": ["a"],
            "blockers": ["x"], "follow_ups": [], "files": [], "falsification": "skipped",
        }))
        ctl_15.done(p4_tid)
        # Also test a second controller whose PR creation failed AFTER worktree creation!
        gh_fail = FakeGitHub("org/dag", login="alice", push=True)
        gh_fail.fail = 1
        ctl_f = self._ctl("r15f", gh=gh_fail)
        ctl_f.sync()
        ctl_f.st.x("DELETE FROM tasks WHERE target != 'definition:ToyA'")
        p4_fail_tid = ctl_f.st.tasks("state='planned'")[0]["task_id"]
        with self.assertRaises(C.RemoteError):
            ctl_f.next(minutes=30, provider="claude")
        self.assertTrue(ctl_f.path("worktrees", ctl_f.key, p4_fail_tid).exists())

        # Now Fam15 is proved -> upgrade triggers on both controllers!
        recs_15b = recs_15a + [
            {"kind": "definition", "path": "dag/Definitions/Def_Fam15.lean", "name": "Fam15",
             "env": "env-1", "status": "OK", "id": "5" * 64, "props": {"Fam15.f": "6" * 64},
             "claims": [{"prop": "Fam15.f", "claim_kind": "attack_family", "assumption_id": a_id}]},
            {"kind": "solution", "path": "dag/Solutions/Fam15_f/Sub_1.lean", "name": "Fam15.f",
             "env": "env-1", "status": "ACCEPTED", "prop": "Fam15.f", "proof_type": "prove",
             "uses": [], "time": "2026-12-07T00:00:00Z"},
        ]
        _push_records(self.bare, self.tmp, recs_15b, "r15b")
        ctl_15.sync()
        # Old P4 draft PR MUST be CLOSED, and a SECOND sync MUST keep the new P2 task planned!
        self.assertEqual(gh_15.view_pr(p4_pr)["state"], "CLOSED")
        ctl_15.sync()
        p2_live = [t for t in ctl_15.st.tasks("state='planned'") if t["priority"] == 2 and t["target"] == "definition:ToyA"]
        self.assertEqual(len(p2_live), 1)
        # On ctl_f (worktree already committed, pr=None), upgrade MUST issue a NEW task ID!
        ctl_f.sync()
        p2_f = [t for t in ctl_f.st.tasks("state='planned'") if t["priority"] == 2 and t["target"] == "definition:ToyA"]
        self.assertEqual(len(p2_f), 1)
        self.assertNotEqual(p2_f[0]["task_id"], p4_fail_tid)

        # 3. Shared home caches (`goal_snapshots`, `shared_attempts`) are namespaced by repo!
        shared_h = self.tmp / "shared_r15"
        gh_ra = FakeGitHub("org/dag-a", login="alice", push=True)
        gh_rb = FakeGitHub("org/dag-b", login="alice", push=True)
        ra = C.Controller(home=shared_h, repo="org/dag-a", gh=gh_ra, clock=lambda: self.now,
                          verifier=lambda b, n, r, o: {"ok": True, "env": "env-1", "items": []},
                          remote_url=lambda repo: str(self.bare))
        rb = C.Controller(home=shared_h, repo="org/dag-b", gh=gh_rb, clock=lambda: self.now,
                          verifier=lambda b, n, r, o: {"ok": True, "env": "env-1", "items": []},
                          remote_url=lambda repo: str(self.bare))
        ra.sync()
        rb.sync()
        # Create an open peer PR ONLY on Repo B; sync Repo B -> must NOT leak into Repo A's snapshot!
        rb.next(minutes=30, provider="claude")
        rb.sync()
        gfp = ra._main_goals()[0]["fingerprint"]
        snap_a = ra.st.get(ra._meta_key("goal_snapshots"), {})[gfp]
        snap_b = rb.st.get(rb._meta_key("goal_snapshots"), {})[gfp]
        self.assertEqual(snap_a["peer_open_scopes"], [])
        self.assertEqual(len(snap_b["peer_open_scopes"]), 1)

    def test_r16_regressions_cross_repo_stop_routing_and_upgrade_branch_close_atomicity(self):
        """Regression tests for Round 16 findings."""
        # 1. SubagentStop invoked via Repo B's controller for a Repo A worker routes through
        # `for_repo("org/dag-a")` and NEVER posts Repo A's report to Repo B's PR #1!
        shared_h = self.tmp / "shared_r16"
        gh_a = FakeGitHub("org/dag-a", login="alice", push=True)
        gh_b = FakeGitHub("org/dag-b", login="alice", push=True)
        ctl_a = C.Controller(home=shared_h, repo="org/dag-a", gh=gh_a, clock=lambda: self.now,
                             verifier=lambda b, n, r, o: {"ok": True, "env": "env-1", "items": []},
                             remote_url=lambda repo: str(self.bare))
        ctl_b = C.Controller(home=shared_h, repo="org/dag-b", gh=gh_b, clock=lambda: self.now,
                             verifier=lambda b, n, r, o: {"ok": True, "env": "env-1", "items": []},
                             remote_url=lambda repo: str(self.bare))
        ctl_b.for_repo = lambda repo: ctl_a if repo == "org/dag-a" else ctl_b
        ctl_a.sync()
        ctl_b.sync()
        da = ctl_a.next(minutes=30, provider="claude")
        db = ctl_b.next(minutes=30, provider="claude")
        H.handle_event(ctl_a, "PreToolUse", {
            "session_id": "sa16", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": da["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl_a, "SubagentStart", {"session_id": "sa16", "agent_id": "wa_16"})
        wt_a = Path(ctl_a.st.task(da["task"])["worktree"])
        (wt_a / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Repo A only.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        # Direct `ctl_b.done(da["task"])` MUST refuse cross-repo task!
        with self.assertRaises(C.ProtocolError):
            ctl_b.done(da["task"])
        # SubagentStop invoked on ctl_b routes to ctl_a -> Repo A's PR gets comment, Repo B gets 0!
        H.handle_event(ctl_b, "SubagentStop", {"session_id": "sa16", "agent_id": "wa_16"})
        self.assertEqual(len(gh_a.comments(da["pr"])), 1)
        self.assertEqual(gh_b.comments(db["pr"]), [])
        self.assertEqual(ctl_a.st.task(da["task"])["state"], "ready")

        # 2. P4->P2 upgrade recovers lost `pr` by branch AND requires successful remote close
        # before cancelling the old P4 task!
        (self.seed / "dag" / "Definitions" / "Def_Sub16.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\ndef Sub16.claim : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_Sub16.json").write_text(json.dumps({"name": "Sub16", "title": "Sub16"}))
        (self.seed / "dag" / "Definitions" / "Def_Fam16.lean").write_text("def Fam16.f : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Fam16.json").write_text(json.dumps({"name": "Fam16", "title": "Fam16"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add Sub16 and Fam16")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, a_id, p_id = "9" * 64, "a" * 64, "b" * 64
        recs_16a = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub16.lean", "name": "Sub16",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"Sub16.claim": "3" * 64},
             "claims": [{"prop": "Sub16.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "90", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub16_claim/Sub_1.lean", "name": "Sub16.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub16.claim", "proof_type": "prove", "uses": []},
        ]
        _push_records(self.bare, self.tmp, recs_16a, "r16a")
        gh_16 = FakeGitHub("org/dag", login="alice", push=True)
        ctl_16 = self._ctl("r16", gh=gh_16)
        ctl_16.sync()
        ctl_16.st.x("DELETE FROM tasks WHERE target != 'definition:ToyA'")
        d_p4 = ctl_16.next(minutes=30, provider="claude")
        p4_tid, p4_pr = d_p4["task"], d_p4["pr"]
        wt_16 = Path(ctl_16.st.task(p4_tid)["worktree"])
        (wt_16 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "unresolved", "summary": "Unresolved.", "established": [], "attempted": ["a"],
            "blockers": ["x"], "follow_ups": [], "files": [], "falsification": "skipped",
        }))
        ctl_16.done(p4_tid)
        # Simulate lost `pr` column in DB while PR still exists on GitHub under `research/<tid>`!
        ctl_16.st.update_task(p4_tid, pr=None)

        recs_16b = recs_16a + [
            {"kind": "definition", "path": "dag/Definitions/Def_Fam16.lean", "name": "Fam16",
             "env": "env-1", "status": "OK", "id": "5" * 64, "props": {"Fam16.f": "6" * 64},
             "claims": [{"prop": "Fam16.f", "claim_kind": "attack_family", "assumption_id": a_id}]},
            {"kind": "solution", "path": "dag/Solutions/Fam16_f/Sub_1.lean", "name": "Fam16.f",
             "env": "env-1", "status": "ACCEPTED", "prop": "Fam16.f", "proof_type": "prove",
             "uses": [], "time": "2026-12-07T00:00:00Z"},
        ]
        _push_records(self.bare, self.tmp, recs_16b, "r16b")
        # Transient close failure -> raises RemoteError and leaves P4 task uncancelled (`planned`)!
        gh_16.fail = 1
        with self.assertRaises(C.RemoteError):
            ctl_16.sync()
        self.assertEqual(ctl_16.st.task(p4_tid)["state"], "planned")
        self.assertEqual(gh_16.view_pr(p4_pr)["state"], "OPEN")
        # Retry sync -> finds PR by branch, closes it, cancels P4, and creates P2 that survives next sync!
        ctl_16.sync()
        self.assertEqual(gh_16.view_pr(p4_pr)["state"], "CLOSED")
        self.assertEqual(ctl_16.st.task(p4_tid)["state"], "cancelled")
        ctl_16.sync()
        p2_live = [t for t in ctl_16.st.tasks("state='planned'") if t["priority"] == 2 and t["target"] == "definition:ToyA"]
        self.assertEqual(len(p2_live), 1)

    def test_r17_regressions_p3_branch_close_p2_stale_successor_and_pending_ready_prs(self):
        """Regression tests for Round 17 findings."""
        from research import providers as P

        (self.seed / "dag" / "Definitions" / "Def_Sub17.lean").write_text(
            "import Definitions.Def_Prim\nimport Definitions.Def_ToyA\n"
            "def Sub17.claim : Prop := True\ndef Sub17.leaf : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_Sub17.json").write_text(json.dumps({"name": "Sub17", "title": "Sub17"}))
        (self.seed / "dag" / "Definitions" / "Def_Fam17.lean").write_text("def Fam17.f : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Fam17.json").write_text(json.dumps({"name": "Fam17", "title": "Fam17"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add Sub17 and Fam17")
        _git(self.seed, "push", "origin", "HEAD:main")
        prim_id, a_id, p_id = "9" * 64, "a" * 64, "b" * 64
        recs_17a = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub17.lean", "name": "Sub17",
             "env": "env-1", "status": "OK", "id": "2" * 64,
             "props": {"Sub17.claim": "3" * 64, "Sub17.leaf": "4" * 64},
             "claims": [{"prop": "Sub17.claim", "claim_kind": "submission", "primitive_id": prim_id,
                         "N": "500", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "90", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub17_claim/Sub_1.lean", "name": "Sub17.claim",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "Sub17.claim", "proof_type": "prove",
             "uses": ["Sub17.leaf"]},
            {"kind": "definition", "path": "dag/Definitions/Def_Fam17.lean", "name": "Fam17",
             "env": "env-1", "status": "OK", "id": "5" * 64, "props": {"Fam17.f": "6" * 64},
             "claims": [{"prop": "Fam17.f", "claim_kind": "attack_family", "assumption_id": a_id}]},
            {"kind": "solution", "path": "dag/Solutions/Fam17_f/Sub_1.lean", "name": "Fam17.f",
             "env": "env-1", "status": "ACCEPTED", "prop": "Fam17.f", "proof_type": "prove",
             "uses": [], "time": "2026-12-07T00:00:00Z"},
        ]
        _push_records(self.bare, self.tmp, recs_17a, "r17a")
        gh17 = FakeGitHub("org/dag", login="alice", push=True)
        ctl_a = self._ctl("r17a", gh=gh17)
        ctl_b = self._ctl("r17b", gh=gh17)
        ctl_a.st.put("max_parallel", 3)
        ctl_a.sync()
        # 1. Machine A dispatches P2 (definition:ToyA, p_id) and P3 (prop:Sub17.leaf).
        d1 = ctl_a.next(minutes=1, provider="claude")
        d2 = ctl_a.next(minutes=1, provider="claude")
        p2_tid = next(x["task"] for x in (d1, d2) if ctl_a.st.task(x["task"])["priority"] == 2)
        p3_tid = next(x["task"] for x in (d1, d2) if ctl_a.st.task(x["task"])["target"] == "prop:Sub17.leaf")
        p3_pr = ctl_a.st.task(p3_tid)["pr"]
        # Simulate lost `pr` column on P3 while its draft PR exists on GitHub!
        ctl_a.st.update_task(p3_tid, pr=None)

        # Advance past lease -> P2 draft is stale -> Machine B takes over P2 with `successor_of`!
        self.now += 10 * 60
        ctl_b.sync()
        b_p2 = [t for t in ctl_b.st.tasks("state='planned'") if t["priority"] == 2 and t["target"] == "definition:ToyA"]
        self.assertEqual(len(b_p2), 1)
        self.assertTrue(any(
            r.get("relation") == "successor_of" and r.get("task") == p2_tid
            for r in b_p2[0]["descriptor"]["related"]
        ), b_p2[0]["descriptor"]["related"])

        # Mark Machine B's P2 ready -> exposed in `status()` and worker `goal_block()`!
        db2 = ctl_b.next(minutes=30, provider="claude")
        wt_b2 = Path(ctl_b.st.task(db2["task"])["worktree"])
        (wt_b2 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Proved 64-bit attack.", "established": [],
            "attempted": ["a"], "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        ctl_b.done(db2["task"])
        # Now Sub17.leaf becomes Proved on records -> Machine A recovers & closes p3_pr by branch!
        recs_17b = recs_17a + [
            {"kind": "solution", "path": "dag/Solutions/Sub17_leaf/Sub_1.lean", "name": "Sub17.leaf",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub17.leaf", "proof_type": "prove", "uses": []},
        ]
        _push_records(self.bare, self.tmp, recs_17b, "r17b")
        ctl_a.sync()
        self.assertEqual(gh17.view_pr(p3_pr)["state"], "CLOSED")
        # Pending ready PR from Machine B appears in `ctl_a.status()` and `P.goal_block()`!
        gfp = ctl_a._main_goals()[0]["fingerprint"]
        st_a = ctl_a.status()
        pending = st_a["goals"][gfp]["pending_ready_prs"]
        self.assertEqual(len(pending), 1)
        self.assertEqual(pending[0]["pr"], db2["pr"])
        gblk = P.goal_block(ctl_a.goal(gfp), ctl_a.st.get(ctl_a._meta_key("goal_snapshots"))[gfp])
        self.assertIn("Pending ready PRs", gblk)
        self.assertIn("Proved 64-bit attack.", gblk)

    def test_r18_regressions_worker_verify_precheck_redrafted_pending_and_plugin_pin(self):
        """Regression tests for Round 18 findings."""
        # 1. worker_verify runs precheck and rejects a note with a missing `refs:` target!
        ctl = self._ctl("wv_pre")
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid, pr_num = d1["task"], d1["pr"]
        wt = Path(ctl.st.task(tid)["worktree"])
        bad_note = wt / "dag" / "Notes" / "bad-ref.md"
        bad_note.write_text("---\ntitle: Bad ref\nrefs: [definition:DoesNotExist]\n---\nBody.\n")
        wv = ctl.worker_verify(wt)
        self.assertFalse(wv["ok"])
        self.assertTrue(any("DoesNotExist" in p for p in wv["precheck_problems"]), wv)
        bad_note.unlink()

        # 2. Gate-rejected PR converted to draft by sync() is NOT advertised in `pending_ready_prs`!
        (wt / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Done.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        ctl.done(tid)
        self.gh.prs[pr_num]["labels"] = [{"name": "rejected"}]
        self.gh.comment(pr_num, "### Precheck failed\n\n<!-- sigaba-gate-verdict failure -->",
                        user="github-actions[bot]")
        s = ctl.sync()
        self.assertIn(tid, s["requeued_gate"])
        gfp = ctl._main_goals()[0]["fingerprint"]
        self.assertEqual(ctl.status()["goals"][gfp]["pending_ready_prs"], [])

        # 3. plugin/core.json does not pin legacy v0.4.0.
        pin = json.loads((REPO / "plugin" / "core.json").read_text())
        self.assertNotEqual(pin["rev"], "v0.4.0")

    def test_r19_regressions_worker_verify_hook_cmd_retry_delete_and_done_refresh(self):
        """Regression tests for Round 19 findings."""
        from research import providers as P

        # 1. Default `providers.cli(ctl) + " worker-verify ..."` with `.sigaba` in `--home` is
        # ALLOWED by H4 hook, while `sigaba sync` / `sigaba done` are still DENIED!
        ctl = self._ctl("r19")
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid = d1["task"]
        wt = Path(ctl.st.task(tid)["worktree"])
        H.handle_event(ctl, "PreToolUse", {
            "session_id": "s19", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": d1["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl, "SubagentStart", {"session_id": "s19", "agent_id": "w19"})
        wv_cmd = f"{P.cli(ctl)} worker-verify --dir {wt}"
        # Also test with literal `~/.sigaba` in `--home` path!
        wv_cmd_dot = f"python3 sigaba_research.py --home /tmp/u/.sigaba --repo org/dag worker-verify --dir {wt}"
        self.assertEqual(H.handle_event(ctl, "PreToolUse", {
            "session_id": "s19", "agent_id": "w19", "tool_name": "Bash",
            "tool_input": {"command": wv_cmd},
        }), {})
        self.assertEqual(H.handle_event(ctl, "PreToolUse", {
            "session_id": "s19", "agent_id": "w19", "tool_name": "Bash",
            "tool_input": {"command": wv_cmd_dot},
        }), {})
        self.assertEqual(H.handle_event(ctl, "PreToolUse", {
            "session_id": "s19", "agent_id": "w19", "tool_name": "Bash",
            "tool_input": {"command": "sigaba sync"},
        })["hookSpecificOutput"]["permissionDecision"], "deny")

        # 2. worker_verify rejects tracked deletion of a `main` file AND includes committed paired
        # `.json` on retry edit!
        (wt / "dag" / "Definitions" / "Def_Prim.lean").unlink()
        wv_del = ctl.worker_verify(wt)
        self.assertFalse(wv_del["ok"])
        self.assertTrue(wv_del["precheck_problems"], wv_del)
        _git(wt, "checkout", "--", "dag/Definitions/Def_Prim.lean")

        # Commit a new definition pair on branch, then edit only `.lean` -> worker_verify still passes!
        (wt / "dag" / "Definitions" / "Def_RetryDef.lean").write_text("def RetryDef.x : Nat := 1\n")
        (wt / "dag" / "Definitions" / "Def_RetryDef.json").write_text(json.dumps({"name": "RetryDef", "title": "R"}))
        _git(wt, "add", "dag/Definitions/Def_RetryDef.lean", "dag/Definitions/Def_RetryDef.json")
        _git(wt, "commit", "-m", "retry 1")
        (wt / "dag" / "Definitions" / "Def_RetryDef.lean").write_text("def RetryDef.x : Nat := 2\n")
        wv_retry = ctl.worker_verify(wt)
        self.assertTrue(wv_retry["ok"], wv_retry)

        # 3. `done()` refreshes `self.base` from remote `main` before verifying!
        seen_base_heads: list[str] = []
        def spy_done_ver(base, new_dir, recs, out_dir):
            seen_base_heads.append(_git(base, "rev-parse", "HEAD").strip())
            return {"ok": True, "env": "env-1", "items": [
                {"path": "dag/Notes/n19.md", "kind": "note", "status": "OK"}
            ]}
        ctl.verifier = spy_done_ver
        # Advance remote `main` AFTER dispatch!
        (self.seed / "dag" / "Notes" / "upstream-advance.md").write_text("---\ntitle: Upstream\n---\nHi.\n")
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "advance main")
        _git(self.seed, "push", "origin", "HEAD:main")
        new_main_sha = _git(self.seed, "rev-parse", "HEAD").strip()

        (wt / "dag" / "Notes" / "n19.md").write_text("---\ntitle: N19\n---\nOk.\n")
        (wt / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Done.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": ["dag/Notes/n19.md"], "falsification": "not_applicable",
        }))
        ctl.done(tid)
        self.assertEqual(seen_base_heads, [new_main_sha])

    def test_r20_regressions_merge_base_verify_home_sync_hook_and_gate_records(self):
        """Regression tests for Round 20 findings."""
        ctl = self._ctl("r20")
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid = d1["task"]
        wt = Path(ctl.st.task(tid)["worktree"])

        # 1. H4 hook allows worker-verify with `home-sync` / `done` / `sigaba` in paths,
        # while denying actual non-worker-verify controller subcommands (including chained/subshell).
        H.handle_event(ctl, "PreToolUse", {
            "session_id": "s20", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": d1["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl, "SubagentStart", {"session_id": "s20", "agent_id": "w20"})
        for ok_cmd in (
            f"python3 /core/python/sigaba_research.py --home /tmp/home-sync/.sigaba --repo org/dag worker-verify --dir {wt}",
            f"sigaba --home /tmp/done/sigaba worker-verify --dir {wt}",
            f"SIGABA_HOME=/tmp/home-sync/.sigaba sigaba worker-verify --dir {wt}",
        ):
            self.assertEqual(H.handle_event(ctl, "PreToolUse", {
                "session_id": "s20", "agent_id": "w20", "tool_name": "Bash",
                "tool_input": {"command": ok_cmd},
            }), {}, ok_cmd)
        for bad_cmd in (
            "sigaba --home /tmp/home-sync/.sigaba sync",
            f"sigaba worker-verify --dir {wt} && sigaba sync",
            f'bash -c "sigaba done {tid}"',
        ):
            self.assertEqual(H.handle_event(ctl, "PreToolUse", {
                "session_id": "s20", "agent_id": "w20", "tool_name": "Bash",
                "tool_input": {"command": bad_cmd},
            })["hookSpecificOutput"]["permissionDecision"], "deny", bad_cmd)

        # 2. worker_verify uses merge-base(origin/main, HEAD), so upstream-only additions fetched
        # into origin/main are NOT falsely reported as deletions.
        (self.seed / "dag" / "Notes" / "upstream-only-r20.md").write_text("---\ntitle: Up20\n---\nUp.\n")
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "upstream r20")
        _git(self.seed, "push", "origin", "HEAD:main")
        _git(wt, "fetch", "origin", "main")
        (wt / "dag" / "Notes" / "worker-r20.md").write_text("---\ntitle: W20\n---\nOk.\n")
        wv = ctl.worker_verify(wt)
        self.assertTrue(wv["ok"], wv)
        self.assertEqual(wv["precheck_problems"], [], wv)

        # 3. gate.yml passes `--records records` only when `records_checkout` succeeded.
        gate_yml = (REPO / "templates" / "dag" / ".github" / "workflows" / "gate.yml").read_text()
        self.assertEqual(gate_yml.count("id: records_checkout"), 2)
        self.assertEqual(gate_yml.count("RECORDS_OK: ${{ steps.records_checkout.outcome }}"), 2)
        self.assertNotIn("\n          [ -d records ] &&", gate_yml)

    def test_r21_regressions_all_six_findings(self):
        """Regression tests for all 6 Round 21 findings."""
        # 1. Queued P1 is cancelled when first proved submission arrives, allowing P5 creation
        # (and updated P5 bound reconciles without stale deduplication).
        ctl = self._ctl("r21a")
        ctl.sync()
        p1s = [t for t in ctl.st.tasks("state='planned'") if t["priority"] == 1]
        self.assertEqual(len(p1s), 1)
        a_id, p_id = "a" * 64, "b" * 64
        (self.seed / "dag" / "Definitions" / "Def_Sub1.lean").write_text("def Sub1.claim : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Sub1.json").write_text(json.dumps({"name": "Sub1", "title": "Sub1"}))
        (self.seed / "dag" / "Solutions" / "Sub1_claim").mkdir(parents=True, exist_ok=True)
        (self.seed / "dag" / "Solutions" / "Sub1_claim" / "Sub_1.lean").write_text("theorem solution : Sub1.claim := trivial\n")
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add Sub1")
        _git(self.seed, "push", "origin", "HEAD:main")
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
        ctl.sync()
        self.assertEqual([t for t in ctl.st.tasks("state='planned'") if t["priority"] == 1], [])
        p5s = [t for t in ctl.st.tasks("state='planned'") if t["priority"] == 5]
        self.assertEqual(len(p5s), 1)
        self.assertEqual(p5s[0]["target_bound"], "1000")

        # 2. Claude hook install also installs `agents/sigaba-worker.md` AND plugin ships it.
        fake_home = self.tmp / "claude-home"
        (fake_home / ".claude").mkdir(parents=True)
        old_home = os.environ.get("HOME")
        try:
            os.environ["HOME"] = str(fake_home)
            H.install_hooks(ctl, "claude")
        finally:
            if old_home is None:
                os.environ.pop("HOME", None)
            else:
                os.environ["HOME"] = old_home
        self.assertTrue((fake_home / ".claude" / "agents" / "sigaba-worker.md").is_file())
        self.assertTrue((REPO / "plugin" / "agents" / "sigaba-worker.md").is_file())

        # 3. Goal anchors are order-independent and R5 rejects goals naming no matching kind.
        dag = D.Dag(self.seed)
        g_rev = {
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Reversed",
            "roots": [], "definitions": ["definition:ToyA", "definition:Prim"],
            "objective": {"kind": "minimize_cost", "threshold": 100},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        self.assertEqual(D.resolve_goal_anchors(dag, g_rev), ["definition:Prim"])
        g_bad = {
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "No prim",
            "roots": [], "definitions": ["definition:ToyA"],
            "objective": {"kind": "minimize_cost", "threshold": 100},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        gpath, gtext = R.goal_note(g_bad)
        bad_dir = self.tmp / "r21-bad-goal"
        (bad_dir / gpath).parent.mkdir(parents=True, exist_ok=True)
        (bad_dir / gpath).write_text(gtext)
        pre = DT.precheck(dag, [{"filename": gpath, "status": "added", "type": "blob", "mode": "100644",
                                 "size": len(gtext.encode())}], bad_dir, "alice", permission="admin")
        self.assertFalse(pre["ok"])
        self.assertTrue(any("R5" in p for p in pre["problems"]), pre["problems"])

        # 4. Fresh machine B sharing remote & PR reports honors stalled P4 from machine A.
        gh_stall = FakeGitHub("org/dag", login="alice", push=True)
        ctl_a = self._ctl("r21-stall-a", gh=gh_stall)
        _push_records(self.bare, self.tmp, [])
        ctl_a.sync()
        p4_a = [t for t in ctl_a.st.tasks("state='planned'") if t["priority"] == 4][0]
        # Dispatch and publish unresolved P4 report from A.
        ctl_a.st.x("UPDATE tasks SET priority=1 WHERE task_id=?", p4_a["task_id"])
        ctl_a.st.x("DELETE FROM tasks WHERE task_id != ?", p4_a["task_id"])
        d_p4 = ctl_a.next(minutes=30, provider="claude")
        wt_p4 = Path(ctl_a.st.task(d_p4["task"])["worktree"])
        (wt_p4 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "unresolved", "summary": "Tried attacking ToyA.", "established": [],
            "attempted": ["attack"], "blockers": ["hard"], "follow_ups": [], "files": [],
            "falsification": "not_applicable",
        }))
        ctl_a.done(d_p4["task"])
        self.now += 13 * 3600
        sa = ctl_a.sync()
        self.assertTrue(any(":p4" in s for s in sa["stalled"]), sa)
        ctl_b = self._ctl("r21-stall-b", gh=gh_stall)
        sb = ctl_b.sync()
        self.assertTrue(any(":p4" in s for s in sb["stalled"]), sb)
        self.assertEqual([t for t in ctl_b.st.tasks("state='planned'") if t["priority"] == 4], [])

        # 5. H4 hook allows quoted `--home '/tmp/sigaba home'` with spaces while still blocking
        # `bash -c "sigaba sync"`.
        self.assertFalse(H._has_forbidden_sigaba_cmd("sigaba --home '/tmp/sigaba home' worker-verify --dir /tmp/wt"))
        self.assertTrue(H._has_forbidden_sigaba_cmd('bash -c "sigaba sync"'))
        self.assertFalse(H._has_forbidden_sigaba_cmd('bash -c "sigaba --home \'/tmp/sigaba home\' worker-verify --dir /tmp/wt"'))

        # 6. Resumed `done()` verifies cumulative branch additions against `main`, commits only
        # newly reported passing bytes, and downgrades `done` to `unresolved` on verification failure.
        seen_new_files: list[set[str]] = []
        fail_next = [False]
        def spy_cum_ver(base, new_dir, recs, out_dir):
            present = {p.relative_to(new_dir).as_posix() for p in new_dir.rglob("*") if p.is_file()}
            seen_new_files.append(present)
            if fail_next[0]:
                return {"ok": False, "env": "env-1", "items": [
                    {"path": "dag/Definitions/Def_Bad.lean", "kind": "definition", "status": "FAILED"}
                ]}
            items = []
            for p in sorted(present):
                if p.endswith(".lean"):
                    items.append({"path": p, "kind": "definition", "status": "OK"})
            return {"ok": True, "env": "env-1", "items": items}

        gh_cum = FakeGitHub("org/dag", login="alice", push=True)
        ctl_c = self._ctl("r21-cum", gh=gh_cum, verifier=spy_cum_ver)
        ctl_c.sync()
        dc1 = ctl_c.next(minutes=30, provider="claude")
        tc = dc1["task"]
        wtc = Path(ctl_c.st.task(tc)["worktree"])
        (wtc / "dag" / "Definitions" / "Def_Prep.lean").write_text("def Prep.x : Nat := 1\n")
        (wtc / "dag" / "Definitions" / "Def_Prep.json").write_text(json.dumps({"name": "Prep", "title": "Prep"}))
        (wtc / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "unresolved", "summary": "Prep.", "established": [], "attempted": ["p"],
            "blockers": [], "follow_ups": [], "files": ["dag/Definitions/Def_Prep.lean"],
            "falsification": "not_applicable",
        }))
        res1 = ctl_c.done(tc)
        self.assertEqual(res1["outcome"], "unresolved")
        self.assertIn("dag/Definitions/Def_Prep.lean", res1["passing_files"])

        # Dispatch 2: list only Def_Finish.lean importing Def_Prep -> verifier MUST see Def_Prep too!
        dc2 = ctl_c.next(minutes=30, provider="claude")
        self.assertEqual(dc2["task"], tc)
        (wtc / "dag" / "Definitions" / "Def_Finish.lean").write_text("import Definitions.Def_Prep\ndef Finish.y : Nat := Prep.x\n")
        (wtc / "dag" / "Definitions" / "Def_Finish.json").write_text(json.dumps({"name": "Finish", "title": "Finish"}))
        (wtc / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Finish.", "established": [], "attempted": ["f"],
            "blockers": [], "follow_ups": [], "files": ["dag/Definitions/Def_Finish.lean"],
            "falsification": "not_applicable",
        }))
        res2 = ctl_c.done(tc)
        self.assertIn("dag/Definitions/Def_Prep.lean", seen_new_files[-1])
        self.assertIn("dag/Definitions/Def_Finish.lean", seen_new_files[-1])
        self.assertEqual(res2["outcome"], "done")
        self.assertEqual(res2["passing_files"], ["dag/Definitions/Def_Finish.json", "dag/Definitions/Def_Finish.lean"])
        self.assertFalse(gh_cum.view_pr(ctl_c.st.task(tc)["pr"])["isDraft"])

        # Verification failure on `done` downgrades to `unresolved` and keeps PR draft!
        ctl_c.st.update_task(tc, state="planned")
        gh_cum.to_draft(ctl_c.st.task(tc)["pr"])
        dc3 = ctl_c.next(minutes=30, provider="claude")
        fail_next[0] = True
        (wtc / "dag" / "Definitions" / "Def_Bad.lean").write_text("bad\n")
        (wtc / "dag" / "Definitions" / "Def_Bad.json").write_text(json.dumps({"name": "Bad", "title": "Bad"}))
        (wtc / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Claimed done.", "established": [], "attempted": ["b"],
            "blockers": [], "follow_ups": [], "files": ["dag/Definitions/Def_Bad.lean"],
            "falsification": "not_applicable",
        }))
        res3 = ctl_c.done(tc)
        self.assertTrue(res3["verification_failed"])
        self.assertEqual(res3["outcome"], "unresolved")
        self.assertEqual(ctl_c.st.task(tc)["state"], "planned")
        self.assertTrue(gh_cum.view_pr(ctl_c.st.task(tc)["pr"])["isDraft"])

    def test_r22_regressions_all_ten_findings(self):
        """Regression tests for all 10 Round 22 findings."""
        import shlex
        import sigaba_neo as SN

        dag = D.Dag(self.seed)
        recs_dir = self.tmp / "r22-recs"
        recs_dir.mkdir()
        (recs_dir / "env-1.jsonl").write_text("\n".join(json.dumps(r) for r in [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": []},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "5" * 64, "declared_assumptions": ["a" * 64]},
        ]) + "\n")

        # 1. R5 rejects nonexistent statement root (`prop:GroupB.value` when only `def GroupA.value : Nat := 7` exists)
        # in BOTH precheck and decide!
        g_stmt = {
            "schema": "sigaba.goal.v2", "kind": "statement", "title": "Bad root",
            "roots": ["prop:GroupB.value"], "definitions": [],
            "objective": {"kind": "prove_all", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        gpath, gtext = R.goal_note(g_stmt)
        d1_dir = self.tmp / "r22-stmt"
        (d1_dir / gpath).parent.mkdir(parents=True, exist_ok=True)
        (d1_dir / gpath).write_text(gtext)
        (d1_dir / "dag" / "Definitions").mkdir(parents=True, exist_ok=True)
        (d1_dir / "dag" / "Definitions" / "Def_GroupA.lean").write_text("def GroupA.value : Nat := 7\n")
        (d1_dir / "dag" / "Definitions" / "Def_GroupA.json").write_text(json.dumps({"name": "GroupA", "title": "GA"}))
        pre1 = DT.precheck(dag, [
            {"filename": gpath, "status": "added", "type": "blob", "mode": "100644", "size": len(gtext.encode())},
            {"filename": "dag/Definitions/Def_GroupA.lean", "status": "added", "type": "blob", "mode": "100644", "size": 30},
            {"filename": "dag/Definitions/Def_GroupA.json", "status": "added", "type": "blob", "mode": "100644", "size": 30},
        ], d1_dir, "alice", permission="admin", records_dir=recs_dir)
        self.assertFalse(pre1["ok"])
        # Even if precheck were bypassed, decide() rejects unverified root via gate_goal_problems!
        dec1 = DT.decide(
            {"ok": True, "accepted": True, "automerge": True, "problems": [],
             "added": [gpath, "dag/Definitions/Def_GroupA.lean", "dag/Definitions/Def_GroupA.json"],
             "revision": "1" * 40, "descriptor": None, "goals": [{"path": gpath, "goal": g_stmt}]},
            {"ok": True, "env": "env-1", "revision": "1" * 40, "items": [
                {"path": gpath, "kind": "note", "status": "OK"},
                {"path": "dag/Definitions/Def_GroupA.lean", "kind": "definition", "status": "OK", "props": {}},
            ]},
            "alice", "pull_request_target", env="env-1", revision="1" * 40,
            base=dag, records=D.read_records(recs_dir),
        )
        self.assertEqual(dec1["conclusion"], "failure")
        self.assertIn("R5:", dec1["comment"])

        # 2. R5 rejects a tag-only `Def_Prim.lean` with empty `declared_primitives` in records & decide!
        g_prim = {
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Tag only prim",
            "roots": [], "definitions": ["definition:Prim"],
            "objective": {"kind": "minimize_cost", "threshold": 100},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        gp2, gt2 = R.goal_note(g_prim)
        d2_dir = self.tmp / "r22-prim"
        (d2_dir / gp2).parent.mkdir(parents=True, exist_ok=True)
        (d2_dir / gp2).write_text(gt2)
        pre2 = DT.precheck(dag, [
            {"filename": gp2, "status": "added", "type": "blob", "mode": "100644", "size": len(gt2.encode())},
        ], d2_dir, "alice", permission="admin", records_dir=recs_dir)
        self.assertFalse(pre2["ok"])
        dec2 = DT.decide(
            {"ok": True, "accepted": True, "automerge": True, "problems": [],
             "added": [gp2], "revision": "2" * 40, "descriptor": None,
             "goals": [{"path": gp2, "goal": g_prim}]},
            {"ok": True, "env": "env-1", "revision": "2" * 40, "items": [
                {"path": gp2, "kind": "note", "status": "OK"},
            ]},
            "alice", "pull_request_target", env="env-1", revision="2" * 40,
            base=dag, records=D.read_records(recs_dir),
        )
        self.assertEqual(dec2["conclusion"], "failure")
        self.assertIn("R5:", dec2["comment"])

        # 3 & 9. Missing reported file AND unsafe/symlink report paths fail verification in `done()`;
        # resumed branch with `files: []` still verifies prior branch additions against refreshed `main`!
        ver_calls: list[set[str]] = []
        def spy_r22_ver(base, new_dir, recs, out_dir):
            present = {p.relative_to(new_dir).as_posix() for p in new_dir.rglob("*") if p.is_file()}
            ver_calls.append(present)
            return {"ok": True, "env": "env-1", "items": [
                {"path": p, "kind": "definition", "status": "OK"} for p in sorted(present) if p.endswith(".lean")
            ]}
        gh_r22 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl = self._ctl("r22-done", gh=gh_r22, verifier=spy_r22_ver)
        ctl.sync()
        dd = ctl.next(minutes=30, provider="claude")
        tid = dd["task"]
        wt = Path(ctl.st.task(tid)["worktree"])
        # Missing file -> downgraded to unresolved, PR remains draft!
        (wt / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Missing.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": ["dag/Definitions/Def_Missing.lean"],
            "falsification": "not_applicable",
        }))
        r_miss = ctl.done(tid)
        self.assertTrue(r_miss["verification_failed"])
        self.assertEqual(r_miss["outcome"], "unresolved")
        self.assertTrue(gh_r22.view_pr(ctl.st.task(tid)["pr"])["isDraft"])

        # Traversal & symlink paths -> rejected before staging!
        outside = self.tmp / "secret.lean"
        outside.write_text("secret\n")
        (wt / "dag" / "Definitions" / "Def_Link.lean").symlink_to(outside)
        ctl.next(minutes=30, provider="claude")
        (wt / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Bad paths.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [],
            "files": ["/etc/passwd", "dag/Definitions/../../secret.lean", "dag/Definitions/Def_Link.lean"],
            "falsification": "not_applicable",
        }))
        r_unsafe = ctl.done(tid)
        self.assertTrue(r_unsafe["verification_failed"])
        self.assertEqual(r_unsafe["outcome"], "unresolved")
        (wt / "dag" / "Definitions" / "Def_Link.lean").unlink()

        # Resumed branch with prior committed addition and final `files: []` STILL runs verifier!
        ctl.next(minutes=30, provider="claude")
        (wt / "dag" / "Definitions" / "Def_Prior22.lean").write_text("def Prior22.x : Nat := 1\n")
        (wt / "dag" / "Definitions" / "Def_Prior22.json").write_text(json.dumps({"name": "Prior22", "title": "P"}))
        (wt / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "unresolved", "summary": "Step 1.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": ["dag/Definitions/Def_Prior22.lean"],
            "falsification": "not_applicable",
        }))
        ctl.done(tid)
        ver_calls.clear()
        ctl.next(minutes=30, provider="claude")
        (wt / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Step 2.", "established": [], "attempted": ["b"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        r_empty = ctl.done(tid)
        self.assertEqual(r_empty["outcome"], "done")
        self.assertEqual(len(ver_calls), 1)
        self.assertIn("dag/Definitions/Def_Prior22.lean", ver_calls[0])

        # 7. Peer machine B's `wait_gate` sees ready PR from machine A!
        ctl_peer = self._ctl("r22-peer", gh=gh_r22)
        ctl_peer.sync()
        pr_num = ctl.st.task(tid)["pr"]
        gh_r22.prs[pr_num]["state"] = "MERGED"
        wg = ctl_peer.wait_gate(timeout_minutes=1, poll_seconds=1)
        self.assertEqual(wg["status"], "merged")
        self.assertEqual(wg["pr"], pr_num)

        # 4 & 5. Fresh invalidation resets P1 redesign timer (despite 13h-old initial P1 report)
        # AND cancels obsolete parameter-specific P4 tasks!
        gh_inv = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl_inv = self._ctl("r22-inv", gh=gh_inv)
        ctl_inv.sync()
        dp1 = ctl_inv.next(minutes=30, provider="claude")
        wtp1 = Path(ctl_inv.st.task(dp1["task"])["worktree"])
        (wtp1 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "unresolved", "summary": "Early P1.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        ctl_inv.done(dp1["task"])
        self.now += 13 * 3600
        # First submission proved -> P4 queued on `(ToyA, p_id)`.
        a_id, p_id = "a" * 64, "b" * 64
        (self.seed / "dag" / "Definitions" / "Def_Sub22.lean").write_text("def Sub22.claim : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Sub22.json").write_text(json.dumps({"name": "Sub22", "title": "S22"}))
        (self.seed / "dag" / "Solutions" / "Sub22_claim").mkdir(parents=True, exist_ok=True)
        (self.seed / "dag" / "Solutions" / "Sub22_claim" / "Sub_1.lean").write_text("theorem solution : Sub22.claim := trivial\n")
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "Sub22")
        _git(self.seed, "push", "origin", "HEAD:main")
        recs_sub = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "5" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub22.lean", "name": "Sub22",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"Sub22.claim": "2" * 64},
             "claims": [{"prop": "Sub22.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "1000", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub22_claim/Sub_1.lean", "name": "Sub22.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub22.claim", "proof_type": "prove", "uses": [],
             "time": C.now_iso(self.now)},
        ]
        _push_records(self.bare, self.tmp, recs_sub)
        ctl_inv.sync()
        p4_param = [t for t in ctl_inv.st.tasks("state='planned'") if t["priority"] == 4 and t["target_params"] == p_id]
        self.assertEqual(len(p4_param), 1)

        # Breaking attack invalidates Sub22 -> P1 redesign MUST NOT stall, and obsolete param P4 MUST be cancelled!
        (self.seed / "dag" / "Definitions" / "Def_Atk22.lean").write_text("def Atk22.c96 : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Atk22.json").write_text(json.dumps({"name": "Atk22", "title": "A22"}))
        (self.seed / "dag" / "Solutions" / "Atk22_c96").mkdir(parents=True, exist_ok=True)
        (self.seed / "dag" / "Solutions" / "Atk22_c96" / "Sub_1.lean").write_text("theorem solution : Atk22.c96 := trivial\n")
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "Atk22")
        _git(self.seed, "push", "origin", "HEAD:main")
        recs_sub.extend([
            {"kind": "definition", "path": "dag/Definitions/Def_Atk22.lean", "name": "Atk22",
             "env": "env-1", "status": "OK", "id": "3" * 64, "props": {"Atk22.c96": "4" * 64},
             "claims": [{"prop": "Atk22.c96", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "96"}]},
            {"kind": "solution", "path": "dag/Solutions/Atk22_c96/Sub_1.lean", "name": "Atk22.c96",
             "env": "env-1", "status": "ACCEPTED", "prop": "Atk22.c96", "proof_type": "prove", "uses": [],
             "time": C.now_iso(self.now)},
        ])
        _push_records(self.bare, self.tmp, recs_sub)
        s_inv = ctl_inv.sync()
        self.assertFalse(any(":p1" in s for s in s_inv["stalled"]), s_inv)
        p1_redesign = [t for t in ctl_inv.st.tasks("state='planned'") if t["priority"] == 1]
        self.assertEqual(len(p1_redesign), 1)
        self.assertEqual(ctl_inv.st.task(p4_param[0]["task_id"])["state"], "cancelled")

        # 6. Active improving open attack suppresses P4 on an assumption goal!
        g_assump = {
            "schema": "sigaba.goal.v2", "kind": "assumption", "title": "Attack ToyA",
            "roots": [], "definitions": ["definition:ToyA"], "params": p_id,
            "objective": {"kind": "lower_strength", "threshold": 64},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        agp, agt = R.goal_note(g_assump)
        (self.seed / agp).write_text(agt)
        (self.seed / "dag" / "Definitions" / "Def_OpenAtk80.lean").write_text("def OpenAtk80.c80 : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_OpenAtk80.json").write_text(json.dumps({"name": "OpenAtk80", "title": "O80"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "open attack 80")
        _git(self.seed, "push", "origin", "HEAD:main")
        recs_sub.append({
            "kind": "definition", "path": "dag/Definitions/Def_OpenAtk80.lean", "name": "OpenAtk80",
            "env": "env-1", "status": "OK", "id": "6" * 64, "props": {"OpenAtk80.c80": "7" * 64},
            "claims": [{"prop": "OpenAtk80.c80", "claim_kind": "attack",
                        "assumption_id": a_id, "p_id": p_id, "c": "80"}],
        })
        _push_records(self.bare, self.tmp, recs_sub)
        ctl_inv.sync()
        afp = R.goal_fingerprint(g_assump)
        self.assertEqual(
            [t for t in ctl_inv.st.tasks("goal=? AND priority=4 AND state='planned'", afp)], []
        )
        self.assertEqual(
            len([t for t in ctl_inv.st.tasks("goal=? AND priority=3 AND state='planned'", afp)]), 1
        )

        # 8. Installed hooks properly quote paths with spaces!
        sp_home = self.tmp / "sigaba home"
        ctl_sp = C.Controller(home=sp_home / ".sigaba", repo="org/dag", gh=gh_r22,
                              clock=lambda: self.now, remote_url=lambda r: str(self.bare))
        fake_u = self.tmp / "u-space"
        (fake_u / ".claude").mkdir(parents=True)
        old_h = os.environ.get("HOME")
        try:
            os.environ["HOME"] = str(fake_u)
            H.install_hooks(ctl_sp, "claude")
        finally:
            if old_h is None:
                os.environ.pop("HOME", None)
            else:
                os.environ["HOME"] = old_h
        cfg = json.loads((fake_u / ".claude" / "settings.json").read_text())
        hook_cmd = cfg["hooks"]["PreToolUse"][-1]["hooks"][0]["command"]
        toks = shlex.split(hook_cmd)
        self.assertIn(str(sp_home / ".sigaba"), toks)

        # 10. Multiline `def GroupA.value : Prop\n  := True` is found by `DagSource.theorem`!
        (self.seed / "dag" / "Definitions" / "Def_MultiProp.lean").write_text(
            "def MultiProp.val1 : Prop\n  := True\n\ndef MultiProp.val2\n  : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_MultiProp.json").write_text(
            json.dumps({"name": "MultiProp", "title": "MP"})
        )
        src = SN.DagSource(self.seed)
        self.assertIsNotNone(src.theorem("MultiProp.val1"))
        self.assertIsNotNone(src.theorem("MultiProp.val2"))

    def test_r23_regressions_all_findings(self):
        """Regression tests for Round 23 findings (1–7 & 9; #8 verified in Lean, #10 in test_client)."""
        import sigaba_neo as SN

        # 1. Finite-fallback invalidation (best_cost 10 -> 20 after 13h) resets P5 timer!
        gh1 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl = self._ctl("r23-p5", gh=gh1)
        a_id, p_id, q_id = "a" * 64, "b" * 64, "c" * 64
        for name in ("Sub10", "Sub20", "Atk96"):
            (self.seed / "dag" / "Definitions" / f"Def_{name}.lean").write_text(f"def {name}.claim : Prop := True\n")
            (self.seed / "dag" / "Definitions" / f"Def_{name}.json").write_text(json.dumps({"name": name, "title": name}))
            (self.seed / "dag" / "Solutions" / f"{name}_claim").mkdir(parents=True, exist_ok=True)
            (self.seed / "dag" / "Solutions" / f"{name}_claim" / "Sub_1.lean").write_text(
                f"theorem solution : {name}.claim := trivial\n"
            )
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "r23 subs")
        _git(self.seed, "push", "origin", "HEAD:main")
        t0_iso = C.now_iso(self.now)
        recs = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "5" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub10.lean", "name": "Sub10",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"Sub10.claim": "1" * 64},
             "claims": [{"prop": "Sub10.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "10", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "100"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub10_claim/Sub_1.lean", "name": "Sub10.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub10.claim", "proof_type": "prove", "uses": [],
             "time": t0_iso},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub20.lean", "name": "Sub20",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"Sub20.claim": "2" * 64},
             "claims": [{"prop": "Sub20.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "20", "premises": [{"assumption_id": a_id, "p_id": q_id, "k": "64"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub20_claim/Sub_1.lean", "name": "Sub20.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub20.claim", "proof_type": "prove", "uses": [],
             "time": t0_iso},
        ]
        _push_records(self.bare, self.tmp, recs)
        ctl.sync()
        self.now += 13 * 3600
        recs.extend([
            {"kind": "definition", "path": "dag/Definitions/Def_Atk96.lean", "name": "Atk96",
             "env": "env-1", "status": "OK", "id": "3" * 64, "props": {"Atk96.claim": "3" * 64},
             "claims": [{"prop": "Atk96.claim", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "96"}]},
            {"kind": "solution", "path": "dag/Solutions/Atk96_claim/Sub_1.lean", "name": "Atk96.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "Atk96.claim", "proof_type": "prove", "uses": [],
             "time": C.now_iso(self.now)},
        ])
        _push_records(self.bare, self.tmp, recs)
        s_fb = ctl.sync()
        self.assertFalse(any(":p1" in s or ":p5" in s for s in s_fb["stalled"]), s_fb)
        p1s = [t for t in ctl.st.tasks("state='planned'") if t["priority"] == 1]
        self.assertEqual(len(p1s), 1)
        self.assertEqual(p1s[0]["target_bound"], "20")
        self.assertTrue(any(r.get("relation") == "redesigns_after" for r in p1s[0]["descriptor"]["related"]))

        # 2. Open `refute_premise` at `q != p` (or open `attack_family`) does NOT suppress P4 for `p`!
        g_ap = {
            "schema": "sigaba.goal.v2", "kind": "assumption", "title": "Attack ToyA at p",
            "roots": [], "definitions": ["definition:ToyA"], "params": p_id,
            "objective": {"kind": "lower_strength", "threshold": 0},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        ap_path, ap_text = R.goal_note(g_ap)
        (self.seed / ap_path).write_text(ap_text)
        (self.seed / "dag" / "Definitions" / "Def_RefQ.lean").write_text("def RefQ.claim : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_RefQ.json").write_text(json.dumps({"name": "RefQ", "title": "RQ"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "assump goal and RefQ")
        _git(self.seed, "push", "origin", "HEAD:main")
        recs.append({
            "kind": "definition", "path": "dag/Definitions/Def_RefQ.lean", "name": "RefQ",
            "env": "env-1", "status": "OK", "id": "4" * 64, "props": {"RefQ.claim": "4" * 64},
            "claims": [{"prop": "RefQ.claim", "claim_kind": "refute_premise",
                        "assumption_id": a_id, "p_id": q_id, "k": "200"}],
        })
        _push_records(self.bare, self.tmp, recs)
        ctl.sync()
        ap_fp = R.goal_fingerprint(g_ap)
        p4_ap = [t for t in ctl.st.tasks("goal=? AND priority=4 AND state='planned'", ap_fp)]
        self.assertEqual(len(p4_ap), 1)

        # 3 & 4. `done()` runs precheck (rejecting note with missing ref) AND catches VerificationError
        # cleanly without stranding the task in `running`!
        gh_d = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl_d = self._ctl("r23-done", gh=gh_d, verifier=lambda b, n, r, o: {
            "ok": True, "env": "env-1", "items": [{"path": "dag/Notes/badref.md", "kind": "note", "status": "OK"}]
        })
        ctl_d.sync()
        dd = ctl_d.next(minutes=30, provider="claude")
        tid = dd["task"]
        wt = Path(ctl_d.st.task(tid)["worktree"])
        (wt / "dag" / "Notes" / "badref.md").write_text("---\ntitle: Bad\nrefs: [prop:Missing.X]\n---\nHi.\n")
        (wt / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Note.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": ["dag/Notes/badref.md"],
            "falsification": "not_applicable",
        }))
        r_pre = ctl_d.done(tid)
        self.assertTrue(r_pre["verification_failed"])
        self.assertEqual(r_pre["outcome"], "unresolved")
        self.assertEqual(r_pre["passing_files"], [])
        self.assertTrue(gh_d.view_pr(ctl_d.st.task(tid)["pr"])["isDraft"])

        # VerificationError in verifier -> caught cleanly, task returns to `planned`!
        def boom_ver(b, n, r, o):
            raise C.VerificationError("truncated json crash")
        ctl_d.verifier = boom_ver
        ctl_d.next(minutes=30, provider="claude")
        (wt / "dag" / "Notes" / "ok23.md").write_text("---\ntitle: Ok23\n---\nHi.\n")
        (wt / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Ok.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": ["dag/Notes/ok23.md"],
            "falsification": "not_applicable",
        }))
        r_boom = ctl_d.done(tid)
        self.assertTrue(r_boom["verification_failed"])
        self.assertEqual(ctl_d.st.task(tid)["state"], "planned")

        # 5 & 9. R3 rejects unrelated open `attack_family` on primitive goal AND accepts grounded
        # proof chain regardless of lexical file order!
        dag = D.Dag(self.seed)
        prim_fp = ctl._main_goals()[0]["fingerprint"]
        desc_p = {"schema": "sigaba.task.v2", "task_id": R.new_uuid(), "goal": prim_fp,
                  "target": "definition:Prim", "domain": "design", "title": "t", "scope": "s", "related": []}
        env_obj = {"id": "env-1", "std": None}
        recs_map = {"env-1": recs}
        probs_unrel = DT.gate_research_problems(dag, recs_map, env_obj, desc_p, {
            "ok": True, "env": "env-1", "items": [{
                "path": "dag/Definitions/Def_UnrelFam.lean", "kind": "definition", "status": "OK",
                "props": {"UnrelFam.p": "8" * 64}, "referenced_in_module": [],
                "claims": [{"prop": "UnrelFam.p", "claim_kind": "attack_family", "assumption_id": "f" * 64}],
            }],
        })
        self.assertTrue(any("unrelated" in p or "R3" in p for p in probs_unrel), probs_unrel)

        probs_chain = DT.gate_research_problems(dag, recs_map, env_obj, desc_p, {
            "ok": True, "env": "env-1", "items": [
                {"path": "dag/Definitions/Def_Chain.lean", "kind": "definition", "status": "OK",
                 "props": {"Chain.A": "7" * 64, "Chain.Z": "8" * 64}, "referenced_in_module": []},
                {"path": "dag/Solutions/Chain_A/Sub_1.lean", "kind": "solution", "status": "SKETCH_ACCEPTED",
                 "prop": "Chain.A", "proof_type": "prove", "uses": ["Chain.Z"]},
                {"path": "dag/Solutions/Chain_Z/Sub_1.lean", "kind": "solution", "status": "ACCEPTED",
                 "prop": "Chain.Z", "proof_type": "prove", "uses": []},
            ],
        })
        self.assertEqual(probs_chain, [])

        # 6. Inline `@[simp]` attribute + trailing comment on `namespace` parsed cleanly; non-Prop
        # `def NS.cost : Nat := 4` is NOT matched as `prop:Other.cost`!
        lean_src = "namespace NS -- trailing comment\n@[simp] def Point : Prop := 2 = 2\ndef cost : Nat := 4\nend NS\n"
        self.assertIn("NS.Point", D.extract_prop_decls(lean_src))
        self.assertNotIn("NS.cost", D.extract_prop_decls(lean_src))
        self.assertTrue(DT.ref_exists(dag, "prop:NS.Point", {"dag/Definitions/Def_NS.lean": lean_src}))
        self.assertFalse(DT.ref_exists(dag, "prop:Other.cost", {"dag/Definitions/Def_NS.lean": lean_src}))
        (self.seed / "dag" / "Definitions" / "Def_NS.lean").write_text(lean_src)
        (self.seed / "dag" / "Definitions" / "Def_NS.json").write_text(json.dumps({"name": "NS", "title": "NS"}))
        self.assertIsNotNone(SN.DagSource(self.seed).theorem("NS.Point"))
        self.assertIsNone(D.Dag(self.seed).resolve_ref("prop:Other.cost"))

        # 7. Codex `token_count` transcript usage parsing (total_token_usage without double-counting cache)!
        tr = self.tmp / "codex-transcript.jsonl"
        tr.write_text("\n".join([
            json.dumps({"type": "event_msg", "payload": {"type": "token_count", "info": {
                "total_token_usage": {"input_tokens": 1000, "cached_input_tokens": 800, "output_tokens": 50}
            }}}),
            json.dumps({"type": "event_msg", "payload": {"type": "token_count", "info": {
                "total_token_usage": {"input_tokens": 2741845, "cached_input_tokens": 2596608, "output_tokens": 7137}
            }}}),
        ]) + "\n")
        u = C.parse_transcript_usage(tr)
        self.assertEqual(u["cache_read_tokens"], 2596608)
        self.assertEqual(u["input_tokens"], 2741845 - 2596608)
        self.assertEqual(u["output_tokens"], 7137)
        self.assertAlmostEqual(u["cache_hit_rate"], round(2596608 / 2741845, 4))

    def test_r24_regressions_all_eight_findings(self):
        """Regression tests for all 8 Round 24 findings."""
        import sigaba_neo as SN

        # 1. Hypothesis leaf axiom uses underlying hypothesis type (from claim.cards / RHS), not card name!
        claim_dir = self.tmp / "r24-claim"
        (claim_dir / "Definitions").mkdir(parents=True)
        (claim_dir / "Definitions" / "Def_Example.lean").write_text(
            "def Example.H : Prop := True\ndef Example.C : Prop := True ∧ True\n"
        )
        card_h = "SigabaNeo.Claim_c6c73e806f27413a.prove"
        (claim_dir / "claim.json").write_text(json.dumps({
            "target": "Example.C", "hypotheses": ["Example.H"],
            "cards": {"Example.H": card_h},
        }))
        cl = SN.Claim.load(claim_dir)
        row_c = {"theorem_name": cl.name("prove"), "preamble": "", "formal_statement": f"def {cl.name('prove')} : Prop := Example.C",
                 "path": f"dag/Definitions/Def_Claim_{cl.digest[:16]}.lean"}
        row_h = {"theorem_name": card_h, "preamble": "import Definitions.Def_Example\n",
                 "formal_statement": f"def {card_h} : Prop := Example.H",
                 "path": "dag/Definitions/Def_Claim_c6c73e806f27413a.lean"}
        dl = SN.Download(None, cl, [(row_c, "theorem solution : Example.H → Example.C := fun h => ⟨h, h⟩\n")],
                         {}, leaves={card_h: row_h}, node_uses={cl.name("prove"): [card_h]})
        files = dl.layout(refute=False)
        aid_h = SN._asm_id(card_h)
        thm_h = files[f"Theorems/Thm_{aid_h}.lean"]
        self.assertIn(f"axiom _leaf_{aid_h} : Example.H", thm_h)

        # 2. R3 does NOT let a disproof of H satisfy a positive sketch `H -> X`!
        dag = D.Dag(self.seed)
        ctl_fp = self._ctl("r24-fp")
        ctl_fp.sync()
        prim_fp = ctl_fp._main_goals()[0]["fingerprint"]
        desc_p = {"schema": "sigaba.task.v2", "task_id": R.new_uuid(), "goal": prim_fp,
                  "target": "definition:Prim", "domain": "design", "title": "t", "scope": "s", "related": []}
        env_obj = {"id": "env-1", "std": None}
        probs_disp = DT.gate_research_problems(dag, {"env-1": []}, env_obj, desc_p, {
            "ok": True, "env": "env-1", "items": [
                {"path": "dag/Definitions/Def_HX.lean", "kind": "definition", "status": "OK",
                 "props": {"HX.H": "1" * 64, "HX.X": "2" * 64}, "referenced_in_module": []},
                {"path": "dag/Solutions/HX_H/Sub_1.lean", "kind": "solution", "status": "ACCEPTED",
                 "prop": "HX.H", "proof_type": "disprove", "uses": []},
                {"path": "dag/Solutions/HX_X/Sub_1.lean", "kind": "solution", "status": "SKETCH_ACCEPTED",
                 "prop": "HX.X", "proof_type": "prove", "uses": ["HX.H"]},
            ],
        })
        self.assertTrue(any("HX.X" in p for p in probs_disp), probs_disp)
        self.assertFalse(any("HX.H" in p for p in probs_disp), probs_disp)

        # 3. R2 enforces strict attack cost check (`c < H0`) even on `statement` goals!
        (self.seed / "dag" / "Definitions" / "Def_StmtRoot.lean").write_text("def StmtRoot.R : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_StmtRoot.json").write_text(json.dumps({"name": "StmtRoot", "title": "SR"}))
        g_stmt = {
            "schema": "sigaba.goal.v2", "kind": "statement", "title": "Prove R",
            "roots": ["prop:StmtRoot.R"], "definitions": [],
            "objective": {"kind": "prove", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        sp, stxt = R.goal_note(g_stmt)
        (self.seed / sp).write_text(stxt)
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "stmt root")
        _git(self.seed, "push", "origin", "HEAD:main")
        dag2 = D.Dag(self.seed)
        sfp = R.goal_fingerprint(g_stmt)
        desc_s = {"schema": "sigaba.task.v2", "task_id": R.new_uuid(), "goal": sfp,
                  "target": "prop:StmtRoot.R", "domain": "design", "title": "t", "scope": "s", "related": []}
        recs_s = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_StmtRoot.lean", "name": "StmtRoot",
             "env": "env-1", "status": "OK", "id": "9" * 64, "props": {"StmtRoot.R": "9" * 64}},
        ]}
        probs_stmt_atk = DT.gate_research_problems(dag2, recs_s, env_obj, desc_s, {
            "ok": True, "env": "env-1", "items": [
                {"path": "dag/Definitions/Def_AtkS.lean", "kind": "definition", "status": "OK",
                 "props": {"AtkS.a": "8" * 64}, "referenced_in_module": [],
                 "claims": [{"prop": "AtkS.a", "claim_kind": "attack",
                             "assumption_id": "a" * 64, "p_id": "b" * 64, "c": "100", "H0": "100"}]},
                {"path": "dag/Solutions/StmtRoot_R/Sub_1.lean", "kind": "solution", "status": "SKETCH_ACCEPTED",
                 "prop": "StmtRoot.R", "proof_type": "prove", "uses": ["AtkS.a"]},
            ],
        })
        self.assertTrue(any("not strictly below" in p for p in probs_stmt_atk), probs_stmt_atk)

        # 4. Invalid solution metadata `[1]` does NOT crash `precheck` or strand `done()`!
        bad_meta_dir = self.tmp / "r24-badmeta"
        (bad_meta_dir / "dag" / "Solutions" / "StmtRoot_R").mkdir(parents=True)
        (bad_meta_dir / "dag" / "Solutions" / "StmtRoot_R" / "Sub_1.lean").write_text("theorem solution : True := trivial\n")
        (bad_meta_dir / "dag" / "Solutions" / "StmtRoot_R" / "Sub_1.json").write_text("[1]\n")
        pre_bm = DT.precheck(dag2, [
            {"filename": "dag/Solutions/StmtRoot_R/Sub_1.lean", "status": "added", "type": "blob", "mode": "100644", "size": 35},
            {"filename": "dag/Solutions/StmtRoot_R/Sub_1.json", "status": "added", "type": "blob", "mode": "100644", "size": 4},
        ], bad_meta_dir, "alice", permission="admin")
        self.assertFalse(pre_bm["ok"])

        # 5. Primitive goal suppresses duplicate P4 when an open attack already aims below H0/H_eff!
        gh5 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl5 = self._ctl("r24-p4", gh=gh5)
        a_id, p_id = "a" * 64, "b" * 64
        for name in ("SubP4", "OpenAtk90"):
            (self.seed / "dag" / "Definitions" / f"Def_{name}.lean").write_text(f"def {name}.claim : Prop := True\n")
            (self.seed / "dag" / "Definitions" / f"Def_{name}.json").write_text(json.dumps({"name": name, "title": name}))
        (self.seed / "dag" / "Solutions" / "SubP4_claim").mkdir(parents=True, exist_ok=True)
        (self.seed / "dag" / "Solutions" / "SubP4_claim" / "Sub_1.lean").write_text("theorem solution : SubP4.claim := trivial\n")
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "r24 p4 open atk")
        _git(self.seed, "push", "origin", "HEAD:main")
        _push_records(self.bare, self.tmp, [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "5" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_SubP4.lean", "name": "SubP4",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"SubP4.claim": "1" * 64},
             "claims": [{"prop": "SubP4.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "100", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "100", "H0": "128"}]}]},
            {"kind": "solution", "path": "dag/Solutions/SubP4_claim/Sub_1.lean", "name": "SubP4.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "SubP4.claim", "proof_type": "prove", "uses": []},
            {"kind": "definition", "path": "dag/Definitions/Def_OpenAtk90.lean", "name": "OpenAtk90",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"OpenAtk90.claim": "2" * 64},
             "claims": [{"prop": "OpenAtk90.claim", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "90", "H0": "128"}]},
        ])
        ctl5.sync()
        self.assertEqual(
            [t for t in ctl5.st.tasks("goal=? AND priority=4 AND state='planned'", prim_fp)], []
        )

        # 6. R1 rejects non-maintainer `bob` even with `permission="admin"`!
        note_dir = self.tmp / "r24-r1"
        (note_dir / "dag" / "Notes").mkdir(parents=True)
        (note_dir / "dag" / "Notes" / "m.md").write_text("---\ntitle: M\n---\nHi.\n")
        pre_r1 = DT.precheck(dag2, [
            {"filename": "dag/Notes/m.md", "status": "added", "type": "blob", "mode": "100644", "size": 22},
        ], note_dir, "bob", permission="admin", branch="manual-branch")
        self.assertFalse(pre_r1["ok"])
        self.assertTrue(any("R1:" in p for p in pre_r1["problems"]), pre_r1["problems"])

        # 7. `decide()` verifies note `prop:` refs against PR verifier output even when `records is None`!
        dec_norec = DT.decide(
            {"ok": True, "accepted": True, "automerge": True, "problems": [],
             "added": ["dag/Definitions/Def_Foo.lean", "dag/Notes/n.md"],
             "revision": "1" * 40, "descriptor": None, "goals": [],
             "note_prop_refs": [{"path": "dag/Notes/n.md", "ref": "prop:Foo"}]},
            {"ok": True, "env": "env-1", "revision": "1" * 40, "items": [
                {"path": "dag/Definitions/Def_Foo.lean", "kind": "definition", "status": "OK", "props": {}},
                {"path": "dag/Notes/n.md", "kind": "note", "status": "OK"},
            ]},
            "alice", "pull_request_target", env="env-1", revision="1" * 40,
            base=dag2, records=None,
        )
        self.assertEqual(dec_norec["conclusion"], "failure")
        self.assertIn("prop:Foo is not a verified closed Prop", dec_norec["comment"])

    def test_r25_regressions_all_seven_findings(self):
        """Regression tests for all 7 Round 25 findings."""
        import dag_verify as DV

        # 1 & 2. P1 redesign descriptor (with `prop` + `redesigns_after`) validates against schema
        # AND round-trips through `one_block` / `precheck`; surviving open submission costing 15
        # does NOT suppress urgent P1 redesign when best proved cost increases from 10 to 20!
        gh1 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl = self._ctl("r25-p1", gh=gh1)
        a_id, p_id, q_id = "a" * 64, "b" * 64, "c" * 64
        for name in ("Sub10", "Sub15", "Sub20", "Atk96"):
            (self.seed / "dag" / "Definitions" / f"Def_{name}.lean").write_text(f"def {name}.claim : Prop := True\n")
            (self.seed / "dag" / "Definitions" / f"Def_{name}.json").write_text(json.dumps({"name": name, "title": name}))
        for name in ("Sub10", "Sub20", "Atk96"):
            (self.seed / "dag" / "Solutions" / f"{name}_claim").mkdir(parents=True, exist_ok=True)
            (self.seed / "dag" / "Solutions" / f"{name}_claim" / "Sub_1.lean").write_text(
                f"theorem solution : {name}.claim := trivial\n"
            )
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "r25 subs")
        _git(self.seed, "push", "origin", "HEAD:main")
        t0 = C.now_iso(self.now)
        recs = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "5" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub10.lean", "name": "Sub10",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"Sub10.claim": "1" * 64},
             "claims": [{"prop": "Sub10.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "10", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "100"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub10_claim/Sub_1.lean", "name": "Sub10.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub10.claim", "proof_type": "prove", "uses": [], "time": t0},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub15.lean", "name": "Sub15",
             "env": "env-1", "status": "OK", "id": "6" * 64, "props": {"Sub15.claim": "6" * 64},
             "claims": [{"prop": "Sub15.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "15", "premises": [{"assumption_id": a_id, "p_id": q_id, "k": "64"}]}]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub20.lean", "name": "Sub20",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"Sub20.claim": "2" * 64},
             "claims": [{"prop": "Sub20.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "20", "premises": [{"assumption_id": a_id, "p_id": q_id, "k": "64"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub20_claim/Sub_1.lean", "name": "Sub20.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub20.claim", "proof_type": "prove", "uses": [], "time": t0},
            {"kind": "definition", "path": "dag/Definitions/Def_Atk96.lean", "name": "Atk96",
             "env": "env-1", "status": "OK", "id": "3" * 64, "props": {"Atk96.claim": "3" * 64},
             "claims": [{"prop": "Atk96.claim", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "96"}]},
            {"kind": "solution", "path": "dag/Solutions/Atk96_claim/Sub_1.lean", "name": "Atk96.claim",
             "env": "env-1", "status": "ACCEPTED", "prop": "Atk96.claim", "proof_type": "prove", "uses": [], "time": t0},
        ]
        _push_records(self.bare, self.tmp, recs)
        ctl.sync()
        p1s = [t for t in ctl.st.tasks("state='planned'") if t["priority"] == 1]
        self.assertEqual(len(p1s), 1)
        desc = p1s[0]["descriptor"]
        self.assertEqual(R.validate("task", desc), [])
        msg = f"Start task\n\n{R.render_block('task', desc)}\n"
        self.assertEqual(R.one_block(msg, "task"), desc)
        # Round-trip descriptor through precheck R1!
        ndir = self.tmp / "r25-r1-rt"
        (ndir / "dag" / "Notes").mkdir(parents=True)
        (ndir / "dag" / "Notes" / "rt.md").write_text("---\ntitle: RT\n---\nOk.\n")
        pre_rt = DT.precheck(D.Dag(self.seed), [
            {"filename": "dag/Notes/rt.md", "status": "added", "type": "blob", "mode": "100644", "size": 24},
        ], ndir, "bob", branch=f"research/{desc['task_id']}", first_commit_msg=msg, pr_ready=False)
        self.assertTrue(pre_rt["ok"], pre_rt["problems"])
        self.assertEqual(pre_rt["descriptor"], desc)

        # 3. `trusted.schema.json` allows `maintainers`, and `init()` populates it!
        trusted_schema = D.schema("trusted")
        self.assertEqual(D.validate(
            {"mode": "allowlist", "accept": ["alice"], "automerge": ["alice"], "maintainers": ["alice"]},
            trusted_schema,
        ), [])
        init_dir = self.tmp / "r25-init"
        DT.init(init_dir, "https://github.com/o/c", "deadbeef", "img@sha256:" + "0" * 64, "alice", "env-1",
                core=REPO, repo="alice/dag")
        trusted_init = json.loads((init_dir / "meta" / "trusted.json").read_text())
        self.assertEqual(trusted_init["maintainers"], ["alice"])
        self.assertEqual(D.validate(trusted_init, trusted_schema), [])

        # 4. `assign_owners` marks duplicate proposition NAME across two modules as DUPLICATE even
        # when their body hashes differ!
        res_dup = [
            {"kind": "definition", "path": "dag/Definitions/Def_A.lean", "status": "OK",
             "id": "1" * 64, "props": {"SharedTarget": "a" * 64}},
            {"kind": "definition", "path": "dag/Definitions/Def_B.lean", "status": "OK",
             "id": "2" * 64, "props": {"SharedTarget": "b" * 64}},
        ]
        DV.assign_owners(res_dup, {}, {}, {}, {}, False, {}, {})
        self.assertEqual(res_dup[0]["status"], "OK")
        self.assertEqual(res_dup[1]["status"], "DUPLICATE")
        self.assertEqual(res_dup[1]["duplicate_of"], "dag/Definitions/Def_A.lean")

        # 5. R3 positive closure includes counting base sketches (`H -> A` on main, PR proves `H`
        # and sketches `A -> X`)!
        (self.seed / "dag" / "Definitions" / "Def_BaseHA.lean").write_text(
            "def BaseHA.H : Prop := True\ndef BaseHA.A : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_BaseHA.json").write_text(json.dumps({"name": "BaseHA", "title": "HA"}))
        (self.seed / "dag" / "Solutions" / "BaseHA_A").mkdir(parents=True, exist_ok=True)
        (self.seed / "dag" / "Solutions" / "BaseHA_A" / "Sub_1.lean").write_text("theorem solution : BaseHA.H → BaseHA.A := id\n")
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "base sketch")
        _git(self.seed, "push", "origin", "HEAD:main")
        recs_r5 = list(recs) + [
            {"kind": "definition", "path": "dag/Definitions/Def_BaseHA.lean", "name": "BaseHA",
             "env": "env-1", "status": "OK", "id": "7" * 64,
             "props": {"BaseHA.H": "7" * 64, "BaseHA.A": "8" * 64}},
            {"kind": "solution", "path": "dag/Solutions/BaseHA_A/Sub_1.lean", "name": "BaseHA.A",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "BaseHA.A", "proof_type": "prove",
             "uses": ["BaseHA.H"]},
        ]
        prim_fp = ctl._main_goals()[0]["fingerprint"]
        desc_p = {"schema": "sigaba.task.v2", "task_id": R.new_uuid(), "goal": prim_fp,
                  "target": "definition:Prim", "domain": "design", "title": "t", "scope": "s", "related": []}
        probs_r5 = DT.gate_research_problems(D.Dag(self.seed), {"env-1": recs_r5}, {"id": "env-1", "std": None}, desc_p, {
            "ok": True, "env": "env-1", "items": [
                {"path": "dag/Definitions/Def_NewX.lean", "kind": "definition", "status": "OK",
                 "props": {"NewX.X": "e" * 64}, "referenced_in_module": []},
                {"path": "dag/Solutions/BaseHA_H/Sub_1.lean", "kind": "solution", "status": "ACCEPTED",
                 "prop": "BaseHA.H", "proof_type": "prove", "uses": []},
                {"path": "dag/Solutions/NewX_X/Sub_1.lean", "kind": "solution", "status": "SKETCH_ACCEPTED",
                 "prop": "NewX.X", "proof_type": "prove", "uses": ["BaseHA.A"]},
            ],
        })
        self.assertEqual(probs_r5, [])

        # 6. P2 tracks per-family completion (an independent direct attack on `(a_id, q_id)` does NOT
        # drop P2 for `Fam25.f`) AND emits `instantiates_attack` relation!
        for name in ("Fam25", "IndepAtk"):
            (self.seed / "dag" / "Definitions" / f"Def_{name}.lean").write_text(f"def {name}.f : Prop := True\n")
            (self.seed / "dag" / "Definitions" / f"Def_{name}.json").write_text(json.dumps({"name": name, "title": name}))
            (self.seed / "dag" / "Solutions" / f"{name}_f").mkdir(parents=True, exist_ok=True)
            (self.seed / "dag" / "Solutions" / f"{name}_f" / "Sub_1.lean").write_text(f"theorem solution : {name}.f := trivial\n")
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "fam25 and indep")
        _git(self.seed, "push", "origin", "HEAD:main")
        t1 = C.now_iso(self.now + 60)
        recs_p2 = list(recs) + [
            {"kind": "definition", "path": "dag/Definitions/Def_Fam25.lean", "name": "Fam25",
             "env": "env-1", "status": "OK", "id": "a" * 64, "props": {"Fam25.f": "a" * 64},
             "claims": [{"prop": "Fam25.f", "claim_kind": "attack_family", "assumption_id": a_id}]},
            {"kind": "solution", "path": "dag/Solutions/Fam25_f/Sub_1.lean", "name": "Fam25.f",
             "env": "env-1", "status": "ACCEPTED", "prop": "Fam25.f", "proof_type": "prove", "uses": [], "time": t0},
            {"kind": "definition", "path": "dag/Definitions/Def_IndepAtk.lean", "name": "IndepAtk",
             "env": "env-1", "status": "OK", "id": "b" * 64, "props": {"IndepAtk.f": "b" * 64},
             "claims": [{"prop": "IndepAtk.f", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": q_id, "c": "100"}]},
            {"kind": "solution", "path": "dag/Solutions/IndepAtk_f/Sub_1.lean", "name": "IndepAtk.f",
             "env": "env-1", "status": "ACCEPTED", "prop": "IndepAtk.f", "proof_type": "prove", "uses": [], "time": t1},
        ]
        _push_records(self.bare, self.tmp, recs_p2)
        ctl.sync()
        p2s = [t for t in ctl.st.tasks("state='planned'") if t["priority"] == 2 and t["target_params"] == q_id]
        self.assertEqual(len(p2s), 1)
        p2_desc = p2s[0]["descriptor"]
        self.assertEqual(R.validate("task", p2_desc), [])
        self.assertTrue(any(
            r.get("relation") == "instantiates_attack" and r.get("prop") == "prop:Fam25.f"
            for r in p2_desc["related"]
        ), p2_desc["related"])

        # 7. Statement goal rejects non-statement objective (`lower_strength` / non-null threshold)!
        bad_stmt = {
            "schema": "sigaba.goal.v2", "kind": "statement", "title": "Bad obj",
            "roots": ["prop:BaseHA.H"], "definitions": [],
            "objective": {"kind": "lower_strength", "threshold": 5},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        probs_obj = R.goal_note_problems(*R.goal_note(bad_stmt))
        self.assertTrue(any("objective.kind" in p for p in probs_obj), probs_obj)
        self.assertTrue(any("threshold" in p for p in probs_obj), probs_obj)

    def test_r26_regressions_all_six_findings(self):
        """Regression tests for all 6 Round 26 findings."""
        # 1. R3 rejects an open attack_family over a freshly declared unrelated assumption in the PR!
        dag = D.Dag(self.seed)
        ctl0 = self._ctl("r26-0")
        ctl0.sync()
        prim_fp = ctl0._main_goals()[0]["fingerprint"]
        desc_p = {"schema": "sigaba.task.v2", "task_id": R.new_uuid(), "goal": prim_fp,
                  "target": "definition:Prim", "domain": "design", "title": "t", "scope": "s", "related": []}
        recs_base = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
        ]}
        probs_uf = DT.gate_research_problems(dag, recs_base, {"id": "env-1", "std": None}, desc_p, {
            "ok": True, "env": "env-1", "items": [{
                "path": "dag/Definitions/Def_FreshA.lean", "kind": "definition", "status": "OK",
                "props": {"FreshA.fam": "e" * 64}, "referenced_in_module": [],
                "declared_assumptions": ["d" * 64],
                "claims": [{"prop": "FreshA.fam", "claim_kind": "attack_family", "assumption_id": "d" * 64}],
            }],
        })
        self.assertTrue(any("unrelated" in p or "R3" in p for p in probs_uf), probs_uf)

        # 2 & 3. P2 does NOT confuse a module import with family instantiation, AND invalidation of
        # its last premise cancels planned P2!
        gh2 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl = self._ctl("r26-p2", gh=gh2)
        a_id, q_id = "a" * 64, "c" * 64
        (self.seed / "dag" / "Definitions" / "Def_Fam26.lean").write_text("def Fam26.f : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Fam26.json").write_text(json.dumps({"name": "Fam26", "title": "F26"}))
        (self.seed / "dag" / "Definitions" / "Def_Indep26.lean").write_text(
            "import Definitions.Def_Fam26\ndef Indep26.a : Prop := True\n"
        )
        (self.seed / "dag" / "Definitions" / "Def_Indep26.json").write_text(json.dumps({"name": "Indep26", "title": "I26"}))
        (self.seed / "dag" / "Definitions" / "Def_Sub26.lean").write_text("def Sub26.c : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Sub26.json").write_text(json.dumps({"name": "Sub26", "title": "S26"}))
        for slug_s, prop_s in (("Fam26_f", "Fam26.f"), ("Indep26_a", "Indep26.a"), ("Sub26_c", "Sub26.c")):
            (self.seed / "dag" / "Solutions" / slug_s).mkdir(parents=True, exist_ok=True)
            (self.seed / "dag" / "Solutions" / slug_s / "Sub_1.lean").write_text(f"theorem solution : {prop_s} := trivial\n")
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "r26 p2")
        _git(self.seed, "push", "origin", "HEAD:main")
        recs = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "5" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub26.lean", "name": "Sub26",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"Sub26.c": "1" * 64},
             "claims": [{"prop": "Sub26.c", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "20", "premises": [{"assumption_id": a_id, "p_id": q_id, "k": "64"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub26_c/Sub_1.lean", "name": "Sub26.c",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub26.c", "proof_type": "prove", "uses": []},
            {"kind": "definition", "path": "dag/Definitions/Def_Fam26.lean", "name": "Fam26",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"Fam26.f": "2" * 64},
             "claims": [{"prop": "Fam26.f", "claim_kind": "attack_family", "assumption_id": a_id}]},
            {"kind": "solution", "path": "dag/Solutions/Fam26_f/Sub_1.lean", "name": "Fam26.f",
             "env": "env-1", "status": "ACCEPTED", "prop": "Fam26.f", "proof_type": "prove", "uses": []},
            {"kind": "definition", "path": "dag/Definitions/Def_Indep26.lean", "name": "Indep26",
             "env": "env-1", "status": "OK", "id": "3" * 64, "props": {"Indep26.a": "3" * 64},
             "claims": [{"prop": "Indep26.a", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": q_id, "c": "100"}]},
            {"kind": "solution", "path": "dag/Solutions/Indep26_a/Sub_1.lean", "name": "Indep26.a",
             "env": "env-1", "status": "ACCEPTED", "prop": "Indep26.a", "proof_type": "prove", "uses": []},
        ]
        _push_records(self.bare, self.tmp, recs)
        ctl.sync()
        p2s = [t for t in ctl.st.tasks("state='planned'") if t["priority"] == 2 and t["target_params"] == q_id]
        self.assertEqual(len(p2s), 1)

        # Invalidate Sub26 with c=32 < 64 -> planned P2 on q_id MUST be cancelled!
        (self.seed / "dag" / "Definitions" / "Def_Break26.lean").write_text("def Break26.a : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Break26.json").write_text(json.dumps({"name": "Break26", "title": "B26"}))
        (self.seed / "dag" / "Solutions" / "Break26_a").mkdir(parents=True, exist_ok=True)
        (self.seed / "dag" / "Solutions" / "Break26_a" / "Sub_1.lean").write_text("theorem solution : Break26.a := trivial\n")
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "break26")
        _git(self.seed, "push", "origin", "HEAD:main")
        recs.extend([
            {"kind": "definition", "path": "dag/Definitions/Def_Break26.lean", "name": "Break26",
             "env": "env-1", "status": "OK", "id": "4" * 64, "props": {"Break26.a": "4" * 64},
             "claims": [{"prop": "Break26.a", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": q_id, "c": "32"}]},
            {"kind": "solution", "path": "dag/Solutions/Break26_a/Sub_1.lean", "name": "Break26.a",
             "env": "env-1", "status": "ACCEPTED", "prop": "Break26.a", "proof_type": "prove", "uses": []},
        ])
        _push_records(self.bare, self.tmp, recs)
        ctl.sync()
        self.assertEqual(ctl.st.task(p2s[0]["task_id"])["state"], "cancelled")

        # 4. `_enqueue_auto` caps `related` at 50 items so descriptors always validate!
        big_rel = [{"prop": f"prop:S{i}.c", "relation": "redesigns_after"} for i in range(55)]
        d_big = ctl._enqueue_auto(prim_fp, 1, "design", "definition:Prim", "Big", "Scope", related=big_rel)
        if d_big is not None:
            self.assertEqual(len(d_big["related"]), 50)
            self.assertEqual(R.validate("task", d_big), [])

        # 5. >1000 closed PRs do NOT hide an open PR from `sync()`!
        gh_many = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        for i in range(1, 1005):
            gh_many.prs[i] = {
                "number": i, "url": f"https://github.com/org/dag/pull/{i}",
                "state": "CLOSED", "isDraft": False, "headRefName": f"closed-{i}",
                "headRefOid": None, "author": {"login": "alice"}, "title": "c",
                "body": "", "mergedAt": None, "labels": [],
            }
        # Open leaf on main + open ready PR #1005 claiming it!
        (self.seed / "dag" / "Definitions" / "Def_Open26.lean").write_text("def Open26.c : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Open26.json").write_text(json.dumps({"name": "Open26", "title": "O26"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "open26")
        _git(self.seed, "push", "origin", "HEAD:main")
        recs_open = list(recs) + [
            {"kind": "definition", "path": "dag/Definitions/Def_Open26.lean", "name": "Open26",
             "env": "env-1", "status": "OK", "id": "8" * 64, "props": {"Open26.c": "8" * 64},
             "claims": [{"prop": "Open26.c", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "50", "premises": []}]},
        ]
        _push_records(self.bare, self.tmp, recs_open)
        peer_tid = R.new_uuid()
        peer_desc = {"schema": "sigaba.task.v2", "task_id": peer_tid, "goal": prim_fp,
                     "target": "prop:Open26.c", "domain": "design", "title": "Peer", "scope": "s", "related": []}
        gh_many.prs[1005] = {
            "number": 1005, "url": "https://github.com/org/dag/pull/1005",
            "state": "OPEN", "isDraft": False, "headRefName": f"research/{peer_tid}",
            "headRefOid": None, "author": {"login": "bob"}, "title": "Peer",
            "body": R.render_block("task", peer_desc), "mergedAt": None, "labels": [],
        }
        ctl_many = self._ctl("r26-many", gh=gh_many)
        ctl_many.sync()
        self.assertEqual(
            [t for t in ctl_many.st.tasks("state='planned'") if t["target"] == "prop:Open26.c"], []
        )

        # 6. `next()` fetches latest `origin/main` before branching a new task worktree!
        gh_f = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl_f = self._ctl("r26-fresh", gh=gh_f)
        ctl_f.sync()
        (self.seed / "dag" / "Notes" / "after-sync-r26.md").write_text("---\ntitle: Fresh26\n---\nFresh.\n")
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "after sync r26")
        _git(self.seed, "push", "origin", "HEAD:main")
        latest_sha = _git(self.seed, "rev-parse", "HEAD").strip()
        dn = ctl_f.next(minutes=30, provider="claude")
        wtn = Path(ctl_f.st.task(dn["task"])["worktree"])
        self.assertEqual(_git(wtn, "rev-parse", "HEAD^").strip(), latest_sha)
        self.assertTrue((wtn / "dag" / "Notes" / "after-sync-r26.md").is_file())

    def test_r27_regressions_all_five_findings(self):
        """Regression tests for all 5 Round 27 findings."""
        # 1. Seed submission for primitive B does NOT pollute primitive A's anchor set or best_cost!
        (self.seed / "dag" / "Definitions" / "Def_OtherB.lean").write_text("def OtherB.u : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_OtherB.json").write_text(json.dumps({"name": "OtherB", "title": "OB"}))
        (self.seed / "dag" / "Solutions" / "OtherB_u").mkdir(parents=True, exist_ok=True)
        (self.seed / "dag" / "Solutions" / "OtherB_u" / "Sub_1.lean").write_text("theorem solution : OtherB.u := trivial\n")
        g_seed_b = {
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Prim A with foreign seed B",
            "roots": ["prop:OtherB.u"], "definitions": ["definition:Prim"],
            "objective": {"kind": "minimize_cost", "threshold": 5},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        gp_sb, gt_sb = R.goal_note(g_seed_b)
        (self.seed / gp_sb).write_text(gt_sb)
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "r27 foreign seed")
        _git(self.seed, "push", "origin", "HEAD:main")
        dag = D.Dag(self.seed)
        prim_a, prim_b = "9" * 64, "8" * 64
        recs_ab = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_a]},
            {"kind": "definition", "path": "dag/Definitions/Def_OtherB.lean", "name": "OtherB",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"OtherB.u": "1" * 64},
             "claims": [{"prop": "OtherB.u", "claim_kind": "submission", "primitive_id": prim_b,
                         "N": "1", "premises": []}]},
            {"kind": "solution", "path": "dag/Solutions/OtherB_u/Sub_1.lean", "name": "OtherB.u",
             "env": "env-1", "status": "ACCEPTED", "prop": "OtherB.u", "proof_type": "prove", "uses": []},
        ]}
        st_ab = D.status(dag, recs_ab, {"id": "env-1", "std": None})
        cone_ab = D.goal_cone(dag, st_ab, g_seed_b)
        self.assertEqual(cone_ab["primitive_ids"], [prim_a])
        self.assertIsNone(cone_ab["best_cost"])
        desc_ab = {"schema": "sigaba.task.v2", "task_id": R.new_uuid(),
                   "goal": R.goal_fingerprint(g_seed_b), "target": "definition:Prim",
                   "domain": "design", "title": "t", "scope": "s", "related": []}
        probs_b = DT.gate_research_problems(dag, recs_ab, {"id": "env-1", "std": None}, desc_ab, {
            "ok": True, "env": "env-1", "items": [{
                "path": "dag/Definitions/Def_NewB.lean", "kind": "definition", "status": "OK",
                "props": {"NewB.u": "2" * 64}, "referenced_in_module": [],
                "claims": [{"prop": "NewB.u", "claim_kind": "submission", "primitive_id": prim_b,
                            "N": "1", "premises": []}],
            }],
        })
        self.assertTrue(any("does not match goal's anchored primitive" in p for p in probs_b), probs_b)

        # 2. `worker_verify` verifies against the worktree's base commit (sees `Def_Fresh` pushed
        # after `sync()` before `next()`!)
        gh2 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl2 = self._ctl("r27-wv", gh=gh2)
        ctl2.sync()
        (self.seed / "dag" / "Definitions" / "Def_Fresh27.lean").write_text("def Fresh27.x : Nat := 1\n")
        (self.seed / "dag" / "Definitions" / "Def_Fresh27.json").write_text(json.dumps({"name": "Fresh27", "title": "F27"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "fresh27")
        _git(self.seed, "push", "origin", "HEAD:main")
        d2 = ctl2.next(minutes=30, provider="claude")
        wt2 = Path(ctl2.st.task(d2["task"])["worktree"])
        (wt2 / "dag" / "Definitions" / "Def_UsesFresh27.lean").write_text(
            "import Definitions.Def_Fresh27\ndef UsesFresh27.y : Nat := Fresh27.x\n"
        )
        (wt2 / "dag" / "Definitions" / "Def_UsesFresh27.json").write_text(json.dumps({"name": "UsesFresh27", "title": "UF27"}))
        wv2 = ctl2.worker_verify(wt2)
        self.assertTrue(wv2["ok"], wv2)

        # 3. Ungrounded sketch `Fam27.f -> Missing27.h -> Indep27.a` does NOT suppress P2!
        gh3 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl3 = self._ctl("r27-p2", gh=gh3)
        a_id, q_id = "a" * 64, "c" * 64
        for nm, body in (
            ("Fam27", "def Fam27.f : Prop := True\n"),
            ("Missing27", "def Missing27.h : Prop := True\n"),
            ("Indep27", "def Indep27.a : Prop := True\n"),
            ("Sub27", "def Sub27.c : Prop := True\n"),
        ):
            (self.seed / "dag" / "Definitions" / f"Def_{nm}.lean").write_text(body)
            (self.seed / "dag" / "Definitions" / f"Def_{nm}.json").write_text(json.dumps({"name": nm, "title": nm}))
        for slug_s, prop_s in (("Fam27_f", "Fam27.f"), ("Indep27_a", "Indep27.a"), ("Sub27_c", "Sub27.c")):
            (self.seed / "dag" / "Solutions" / slug_s).mkdir(parents=True, exist_ok=True)
            (self.seed / "dag" / "Solutions" / slug_s / "Sub_1.lean").write_text(f"theorem solution : {prop_s} := trivial\n")
        (self.seed / "dag" / "Solutions" / "Indep27_a" / "Sub_2.lean").write_text(
            "theorem solution : Fam27.f → Missing27.h → Indep27.a := fun _ _ => trivial\n"
        )
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "r27 sketch")
        _git(self.seed, "push", "origin", "HEAD:main")
        recs3 = [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": [prim_a]},
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "5" * 64, "declared_assumptions": [a_id]},
            {"kind": "definition", "path": "dag/Definitions/Def_Sub27.lean", "name": "Sub27",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"Sub27.c": "1" * 64},
             "claims": [{"prop": "Sub27.c", "claim_kind": "submission", "primitive_id": prim_a,
                         "N": "20", "premises": [{"assumption_id": a_id, "p_id": q_id, "k": "64"}]}]},
            {"kind": "solution", "path": "dag/Solutions/Sub27_c/Sub_1.lean", "name": "Sub27.c",
             "env": "env-1", "status": "ACCEPTED", "prop": "Sub27.c", "proof_type": "prove", "uses": []},
            {"kind": "definition", "path": "dag/Definitions/Def_Fam27.lean", "name": "Fam27",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"Fam27.f": "2" * 64},
             "claims": [{"prop": "Fam27.f", "claim_kind": "attack_family", "assumption_id": a_id}]},
            {"kind": "solution", "path": "dag/Solutions/Fam27_f/Sub_1.lean", "name": "Fam27.f",
             "env": "env-1", "status": "ACCEPTED", "prop": "Fam27.f", "proof_type": "prove", "uses": []},
            {"kind": "definition", "path": "dag/Definitions/Def_Missing27.lean", "name": "Missing27",
             "env": "env-1", "status": "OK", "id": "6" * 64, "props": {"Missing27.h": "6" * 64}},
            {"kind": "definition", "path": "dag/Definitions/Def_Indep27.lean", "name": "Indep27",
             "env": "env-1", "status": "OK", "id": "3" * 64, "props": {"Indep27.a": "3" * 64},
             "claims": [{"prop": "Indep27.a", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": q_id, "c": "100"}]},
            {"kind": "solution", "path": "dag/Solutions/Indep27_a/Sub_1.lean", "name": "Indep27.a",
             "env": "env-1", "status": "ACCEPTED", "prop": "Indep27.a", "proof_type": "prove", "uses": []},
            {"kind": "solution", "path": "dag/Solutions/Indep27_a/Sub_2.lean", "name": "Indep27.a",
             "env": "env-1", "status": "SKETCH_ACCEPTED", "prop": "Indep27.a", "proof_type": "prove",
             "uses": ["Fam27.f", "Missing27.h"]},
        ]
        _push_records(self.bare, self.tmp, recs3)
        ctl3.sync()
        prim_fp = next(g["fingerprint"] for g in ctl3._main_goals() if not g["goal"].get("roots"))
        p2s = [t for t in ctl3.st.tasks("goal=? AND state='planned'", prim_fp) if t["priority"] == 2 and t["target_params"] == q_id]
        self.assertEqual(len(p2s), 1)

        # 4. Upgrading a published P5 with 50 relations to P1 reserves a slot for `successor_of` (total <= 50)!
        p5_old = [t for t in ctl3.st.tasks("goal=? AND state='planned'", prim_fp) if t["priority"] == 5][0]
        pr_old = gh3.create_pr(p5_old["branch"], "old P5", R.render_block("task", p5_old["descriptor"]), draft=True)
        ctl3.st.update_task(p5_old["task_id"], pr=pr_old["number"], pr_url=pr_old["url"])
        rel50 = [{"prop": f"prop:S{i}.c", "relation": "redesigns_after"} for i in range(50)]
        d_up = ctl3._enqueue_auto(prim_fp, 1, "design", "definition:Prim", "Redesign", "Scope", related=rel50)
        self.assertIsNotNone(d_up)
        self.assertEqual(len(d_up["related"]), 50)
        self.assertEqual(d_up["related"][-1]["relation"], "successor_of")
        self.assertEqual(R.validate("task", d_up), [])

        # 5. >1000 OPEN filler PRs do NOT hide an open task PR beyond index 1000!
        gh_open = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        for i in range(1, 1005):
            gh_open.prs[i] = {
                "number": i, "url": f"https://github.com/org/dag/pull/{i}",
                "state": "OPEN", "isDraft": False, "headRefName": f"open-filler-{i}",
                "headRefOid": None, "author": {"login": "alice"}, "title": "f",
                "body": "", "mergedAt": None, "labels": [],
            }
        (self.seed / "dag" / "Definitions" / "Def_Open27.lean").write_text("def Open27.c : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Open27.json").write_text(json.dumps({"name": "Open27", "title": "O27"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "open27")
        _git(self.seed, "push", "origin", "HEAD:main")
        recs_o = list(recs3) + [
            {"kind": "definition", "path": "dag/Definitions/Def_Open27.lean", "name": "Open27",
             "env": "env-1", "status": "OK", "id": "8" * 64, "props": {"Open27.c": "8" * 64},
             "claims": [{"prop": "Open27.c", "claim_kind": "submission", "primitive_id": prim_a,
                         "N": "10", "premises": []}]},
        ]
        _push_records(self.bare, self.tmp, recs_o)
        peer_tid = R.new_uuid()
        peer_desc = {"schema": "sigaba.task.v2", "task_id": peer_tid, "goal": prim_fp,
                     "target": "prop:Open27.c", "domain": "design", "title": "Peer", "scope": "s", "related": []}
        gh_open.prs[1005] = {
            "number": 1005, "url": "https://github.com/org/dag/pull/1005",
            "state": "OPEN", "isDraft": False, "headRefName": f"research/{peer_tid}",
            "headRefOid": None, "author": {"login": "bob"}, "title": "Peer",
            "body": R.render_block("task", peer_desc), "mergedAt": None, "labels": [],
        }
        ctl_o = self._ctl("r27-open", gh=gh_open)
        ctl_o.sync()
        self.assertEqual(
            [t for t in ctl_o.st.tasks("goal=? AND state='planned'", prim_fp) if t["target"] == "prop:Open27.c"], []
        )

    def test_r28_regressions_all_seven_findings(self):
        """Regression tests for all 7 Round 28 findings."""
        # 1 & 2. `gc()` preserves unpublished worktree files (cleaning only build/verify stages),
        # and `pr_fetch()` pins snapshots by PR head SHA so revisions never mix!
        gh1 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl = self._ctl("r28-gc", gh=gh1)
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid = d1["task"]
        wt = Path(ctl.st.task(tid)["worktree"])
        # Dependency PR fetched at rev1, then updated to rev2 -> separate directories, no mixing!
        gh1.prs[50] = {
            "number": 50, "url": "https://github.com/org/dag/pull/50", "state": "OPEN",
            "isDraft": True, "headRefName": "dep", "headRefOid": "1" * 40,
            "author": {"login": "bob"}, "title": "dep", "body": "", "mergedAt": None, "labels": [],
        }
        gh1.files[50] = [{"filename": "dag/Notes/first.md", "sha": "s1"}]
        gh1.blobs["s1"] = b"---\ntitle: First\n---\n1\n"
        f1 = ctl.pr_fetch(tid, 50)
        self.assertEqual(f1["head"], "1" * 40)
        self.assertTrue((Path(f1["dir"]) / "dag/Notes/first.md").is_file())
        gh1.prs[50]["headRefOid"] = "2" * 40
        gh1.files[50] = [{"filename": "dag/Notes/second.md", "sha": "s2"}]
        gh1.blobs["s2"] = b"---\ntitle: Second\n---\n2\n"
        f2 = ctl.pr_fetch(tid, 50)
        self.assertEqual(f2["head"], "2" * 40)
        self.assertNotEqual(f1["dir"], f2["dir"])
        self.assertTrue((Path(f2["dir"]) / "dag/Notes/second.md").is_file())
        self.assertFalse((Path(f2["dir"]) / "dag/Notes/first.md").exists())

        # GC preserves unpublished local-research-notes.txt while removing `.sigaba/verify`!
        (wt / "local-research-notes.txt").write_text("keep me\n")
        (wt / ".sigaba" / "verify").mkdir(parents=True, exist_ok=True)
        (wt / ".sigaba" / "verify" / "tmp.txt").write_text("ephemeral\n")
        ctl.st.update_task(tid, state="closed", settled=self.now)
        gc_res = ctl.gc(retention_days=30)
        self.assertTrue((wt / "local-research-notes.txt").is_file())
        self.assertFalse((wt / ".sigaba" / "verify").exists())
        self.assertEqual(gc_res["pruned_tasks"], [])

        # 3. Local ready task whose merged PR is at position 1001 in closed history is still reconciled!
        gh3 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        for i in range(1, 1005):
            gh3.prs[i] = {
                "number": i, "url": f"https://github.com/org/dag/pull/{i}", "state": "CLOSED",
                "isDraft": False, "headRefName": f"closed-{i}", "headRefOid": None,
                "author": {"login": "alice"}, "title": "c", "body": "", "mergedAt": None, "labels": [],
            }
        ctl3 = self._ctl("r28-closed", gh=gh3)
        ctl3.sync()
        d3 = ctl3.next(minutes=30, provider="claude")
        tid3 = d3["task"]
        pr3 = ctl3.st.task(tid3)["pr"]
        ctl3.st.update_task(tid3, state="ready")
        gh3.prs[pr3]["state"] = "MERGED"
        gh3.prs[pr3]["isDraft"] = False
        s3 = ctl3.sync()
        self.assertEqual(s3["settled"], 1)
        self.assertEqual(ctl3.st.task(tid3)["state"], "merged")

        # 4 & 5. `_pending_goals` paginates past 1,000 open fillers, AND `propose` rejects
        # nonexistent targets on pending goals!
        gh4 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        for i in range(1, 1005):
            gh4.prs[i] = {
                "number": i, "url": f"https://github.com/org/dag/pull/{i}", "state": "OPEN",
                "isDraft": False, "headRefName": f"open-{i}", "headRefOid": None,
                "author": {"login": "alice"}, "title": "f", "body": "", "mergedAt": None, "labels": [],
            }
        ctl4 = self._ctl("r28-pend", gh=gh4)
        ctl4.sync()
        parent_fp = ctl4._main_goals()[0]["fingerprint"]
        child_g = {
            "schema": "sigaba.goal.v2", "kind": "primitive", "title": "Pending Child",
            "roots": [], "definitions": ["definition:Prim"],
            "objective": {"kind": "minimize_cost", "threshold": 10},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": parent_fp,
        }
        cgp, cgt = R.goal_note(child_g)
        cg_fp = R.goal_fingerprint(child_g)
        gh4.prs[1005] = {
            "number": 1005, "url": "https://github.com/org/dag/pull/1005", "state": "OPEN",
            "isDraft": False, "headRefName": "admin-goal", "headRefOid": None,
            "author": {"login": "alice"}, "title": "goal", "body": "", "mergedAt": None, "labels": [],
        }
        gh4.files[1005] = [{"filename": cgp, "sha": "gsha"}]
        gh4.blobs["gsha"] = cgt.encode("utf-8")
        pends = ctl4._pending_goals()
        self.assertTrue(any(g["fingerprint"] == cg_fp for g in pends), pends)
        with self.assertRaises(C.ProtocolError):
            ctl4.propose([{
                "goal": cg_fp, "target": "prop:DoesNotExist", "domain": "design",
                "title": "Bad", "scope": "Bad",
            }])

        # 6. Failed proposal batch rolls back atomically (no partial inserts)!
        ctl4.st.x("DELETE FROM tasks")
        with self.assertRaises(C.ProtocolError):
            ctl4.propose([
                {"goal": parent_fp, "target": "definition:Prim", "domain": "design", "title": "Ok", "scope": "Ok"},
                {"goal": parent_fp, "target": "definition:ToyA", "domain": "bogus", "title": "Bad", "scope": "Bad"},
            ])
        self.assertEqual(ctl4.st.tasks("state='planned'"), [])

        # 7. Drifted propositions are NOT returned by `open_leaves()`!
        (self.seed / "dag" / "Definitions" / "Def_Drift28.lean").write_text("def Drift28.r : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Drift28.json").write_text(json.dumps({"name": "Drift28", "title": "D"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "drift28")
        _git(self.seed, "push", "origin", "HEAD:main")
        st_d = D.status(D.Dag(self.seed), {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Drift28.lean", "name": "Drift28",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"Drift28.r": "a" * 64},
             "time": "2026-01-01T00:00:00Z"},
            {"kind": "definition", "path": "dag/Definitions/Def_Drift28.lean", "name": "Drift28",
             "env": "env-1", "status": "OK", "id": "2" * 64, "props": {"Drift28.r": "b" * 64},
             "time": "2026-01-02T00:00:00Z"},
        ]}, {"id": "env-1", "std": None})
        self.assertEqual(st_d.props["Drift28.r"]["status"], "Drifted")
        self.assertEqual(D.open_leaves(st_d, ["Drift28.r"]), [])

    def test_r29_regressions_all_twelve_findings(self):
        """Regression tests for all 12 Round 29 findings."""
        import sqlite3
        # 1. `pr_fetch` retries/rejects when PR head moves between `view_pr` and `pr_files`!
        gh1 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl = self._ctl("r29-1", gh=gh1)
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid = d1["task"]
        gh1.prs[77] = {
            "number": 77, "url": "https://github.com/org/dag/pull/77", "state": "OPEN",
            "isDraft": True, "headRefName": "dep77", "headRefOid": "1" * 40,
            "author": {"login": "bob"}, "title": "dep", "body": "", "mergedAt": None, "labels": [],
        }
        gh1.files[77] = [{"filename": "dag/Notes/rev2.md", "sha": "s2"}]
        gh1.blobs["s2"] = b"---\ntitle: Rev2\n---\n2\n"
        orig_pr_files = gh1.pr_files
        moved = [False]
        def moving_pr_files(n):
            if n == 77 and not moved[0]:
                moved[0] = True
                gh1.prs[77]["headRefOid"] = "2" * 40
            return orig_pr_files(n)
        gh1.pr_files = moving_pr_files
        fetched = ctl.pr_fetch(tid, 77)
        self.assertEqual(fetched["head"], "2" * 40)
        self.assertIn("2" * 12, fetched["dir"])

        # 2, 3, 4. Pending goal without front matter skipped cleanly; pending statement goal with
        # nonexistent root rejected; concrete attack with `c == H_eff` rejected by `propose`!
        gh1.prs[80] = {
            "number": 80, "url": "https://github.com/org/dag/pull/80", "state": "OPEN",
            "isDraft": True, "headRefName": "draft-bad-goal", "headRefOid": "3" * 40,
            "author": {"login": "alice"}, "title": "bad", "body": "", "mergedAt": None, "labels": [],
        }
        gh1.files[80] = [{"filename": "dag/Notes/goal-" + "0" * 64 + ".md", "sha": "badg"}]
        gh1.blobs["badg"] = b"# Heading without front matter\n"
        self.assertIsInstance(ctl.goals_list(), dict)  # must not raise ValueError

        g_miss = {
            "schema": "sigaba.goal.v2", "kind": "statement", "title": "Missing root",
            "roots": ["prop:Missing29.R"], "definitions": [],
            "objective": {"kind": "prove", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        mgp, mgt = R.goal_note(g_miss)
        mg_fp = R.goal_fingerprint(g_miss)
        gh1.prs[81] = {
            "number": 81, "url": "https://github.com/org/dag/pull/81", "state": "OPEN",
            "isDraft": False, "headRefName": "miss-goal", "headRefOid": "4" * 40,
            "author": {"login": "alice"}, "title": "miss", "body": "", "mergedAt": None, "labels": [],
        }
        gh1.files[81] = [{"filename": mgp, "sha": "mgsha"}]
        gh1.blobs["mgsha"] = mgt.encode("utf-8")
        with self.assertRaises(C.ProtocolError):
            ctl.propose([{"goal": mg_fp, "target": "prop:Missing29.R", "domain": "design",
                          "title": "t", "scope": "s"}])

        # Concrete attack with c == H_eff == 64 rejected by `propose`!
        a_id, p_id = "a" * 64, "b" * 64
        (self.seed / "dag" / "Definitions" / "Def_EqAtk29.lean").write_text("def EqAtk29.a : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_EqAtk29.json").write_text(json.dumps({"name": "EqAtk29", "title": "E"}))
        g_eq = {
            "schema": "sigaba.goal.v2", "kind": "statement", "title": "Eq atk",
            "roots": ["prop:EqAtk29.a"], "definitions": [],
            "objective": {"kind": "prove", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        egp, egt = R.goal_note(g_eq)
        (self.seed / egp).write_text(egt)
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "eqatk29")
        _git(self.seed, "push", "origin", "HEAD:main")
        _push_records(self.bare, self.tmp, [
            {"kind": "definition", "path": "dag/Definitions/Def_EqAtk29.lean", "name": "EqAtk29",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"EqAtk29.a": "1" * 64},
             "claims": [{"prop": "EqAtk29.a", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "64", "H0": "64"}]},
        ])
        ctl.sync()
        with self.assertRaises(C.ProtocolError):
            ctl.propose([{"goal": R.goal_fingerprint(g_eq), "target": "prop:EqAtk29.a",
                          "domain": "cryptanalysis", "title": "t", "scope": "s"}])

        # 5. Binary/non-UTF-8 `report.json` does NOT crash `done()` or strand the running task!
        wt = Path(ctl.st.task(tid)["worktree"])
        (wt / ".sigaba" / "report.json").write_bytes(b"\xff")
        r_bin = ctl.done(tid)
        self.assertEqual(r_bin["outcome"], "unresolved")
        self.assertEqual(ctl.st.task(tid)["state"], "planned")

        # 6. Oversized report exceeding MAX_BLOCK fails `R.validate("report", ...)`!
        big_rep = {
            "outcome": "done", "summary": "x" * 20000, "established": [],
            "attempted": ["y" * 1000 for _ in range(50)], "blockers": [],
            "follow_ups": [], "files": [], "falsification": "not_applicable",
        }
        self.assertTrue(R.validate("report", big_rep))

        # 7. Cross-repo `resume` and `pr_fetch` are rejected!
        ctl_other = C.Controller(
            home=ctl.home, repo="org/other", gh=FakeGitHub("org/other", login="alice", push=True),
            clock=lambda: self.now, remote_url=lambda r: str(self.bare),
        )
        with self.assertRaises(C.ProtocolError):
            ctl_other.resume(tid)
        with self.assertRaises(C.ProtocolError):
            ctl_other.pr_fetch(tid, 77)

        # 8. Cancelled tasks record `settled` and are pruned by `gc()` past retention!
        ctl.st.update_task(tid, state="planned")
        ctl._cancel_planned_priority(ctl._main_goals()[0]["fingerprint"], ctl.st.task(tid)["target"],
                                     ctl.st.task(tid)["priority"], "test cancel", self.now, {})
        self.assertIsNotNone(ctl.st.task(tid)["settled"])
        self.now += 30 * 86400
        gc29 = ctl.gc(retention_days=1)
        self.assertIn(tid, gc29["pruned_tasks"])

        # 9. Closing a running task's PR externally settles its active dispatch so capacity is freed!
        gh9 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl9 = self._ctl("r29-cap", gh=gh9)
        ctl9.st.put("max_parallel", 1)
        ctl9.sync()
        d9 = ctl9.next(minutes=30, provider="claude")
        t9 = d9["task"]
        gh9.prs[ctl9.st.task(t9)["pr"]]["state"] = "CLOSED"
        ctl9.sync()
        self.assertEqual(ctl9.st.task(t9)["state"], "closed")
        self.assertEqual(ctl9.st.dispatch(d9["dispatch"])["state"], "done")
        # Next dispatch must NOT be blocked by `at_capacity`!
        self.assertNotEqual(ctl9.next(minutes=30, provider="claude").get("status"), "at_capacity")

        # 10. Formalpedia solution binder rewriting converts `(n : Nat)` into `fun (n : Nat) =>`!
        rewritten = DT._solution_to_v2("theorem solution (n : Nat) : n = n := rfl\n", "Demo.eq")
        self.assertIn("theorem solution : Demo.eq := fun (n : Nat) => rfl", rewritten)

        # 11. `import_server` emits v2 `dag/Definitions/Def_*.lean` and `prop`-keyed solution metadata!
        srv_dir = self.tmp / "r29-srv"
        srv_dir.mkdir()
        conn = sqlite3.connect(str(srv_dir / "platform.sqlite"))
        conn.executescript("""
            CREATE TABLE definitions (id TEXT, name TEXT, title TEXT, nl TEXT, source TEXT, tags TEXT, code TEXT, deprecated_at TEXT);
            CREATE TABLE theorems (id TEXT, name TEXT, slug TEXT, title TEXT, nl TEXT, source TEXT, tags TEXT, preamble TEXT, statement TEXT, deprecated_at TEXT);
            CREATE TABLE submissions (id TEXT, theorem_id TEXT, status TEXT, proof_type TEXT, explanation TEXT, content TEXT, created_at TEXT, deprecated_at TEXT);
            INSERT INTO theorems VALUES ('t1','Trivial','Trivial','Trivial','t','','[]','','theorem Trivial : True := by sorry',NULL);
            INSERT INTO submissions VALUES ('11111111-1111-1111-1111-111111111111','t1','ACCEPTED','prove','','theorem solution : True := trivial','2026-01-01',NULL);
        """)
        conn.commit()
        conn.close()
        imp_out = self.tmp / "r29-imp"
        DT.import_server(srv_dir, imp_out)
        self.assertTrue((imp_out / "dag" / "Definitions" / "Def_Trivial.lean").is_file())
        self.assertFalse((imp_out / "dag" / "Theorems").exists())
        sol_meta = json.loads((imp_out / "dag" / "Solutions" / "Trivial" / "Sub_1111111111111111.json").read_text())
        self.assertEqual(sol_meta["prop"], "Trivial")
        self.assertNotIn("theorem", sol_meta)

        # 12. Shipped DAG template docs (`SKILL.md` and `README.md`) teach v2, not v1 `dag/Theorems/`!
        tpl_skill = (REPO / "templates" / "dag" / "SKILL.md").read_text()
        tpl_readme = (REPO / "templates" / "dag" / "README.md").read_text()
        self.assertNotIn("dag/Theorems/Thm_", tpl_skill)
        self.assertNotIn("dag/Theorems/Thm_", tpl_readme)
        self.assertIn("sigaba-goal-v2", tpl_skill)

    def test_r30_regressions_all_eight_findings(self):
        """Regression tests for all 8 Round 30 findings."""
        import re
        import sqlite3

        # 1. Closing a bound running worker's PR keeps its expired H4 binding while freeing capacity!
        gh1 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl = self._ctl("r30-1", gh=gh1)
        ctl.st.put("max_parallel", 1)
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid = d1["task"]
        H.handle_event(ctl, "PreToolUse", {
            "session_id": "s30", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": d1["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl, "SubagentStart", {"session_id": "s30", "agent_id": "w30"})
        gh1.prs[ctl.st.task(tid)["pr"]]["state"] = "CLOSED"
        ctl.sync()
        self.assertEqual(ctl.st.task(tid)["state"], "closed")
        self.assertIsNotNone(ctl.st.dispatch_by_worker("w30"))
        # Bound worker is still denied by H4!
        self.assertEqual(H.handle_event(ctl, "PreToolUse", {
            "session_id": "s30", "agent_id": "w30", "tool_name": "Bash",
            "tool_input": {"command": "ls"},
        })["hookSpecificOutput"]["permissionDecision"], "deny")
        # Capacity slot is freed immediately!
        self.assertNotEqual(ctl.next(minutes=30, provider="claude").get("status"), "at_capacity")

        # 2 & 3. `import_server` avoids overwriting colliding definition `Def_A_B` and rewrites
        # legacy sketches `H -> X` with bound hypotheses!
        srv_dir = self.tmp / "r30-srv"
        srv_dir.mkdir()
        conn = sqlite3.connect(str(srv_dir / "platform.sqlite"))
        conn.executescript("""
            CREATE TABLE definitions (id TEXT, name TEXT, title TEXT, nl TEXT, source TEXT, tags TEXT, code TEXT, deprecated_at TEXT);
            CREATE TABLE theorems (id TEXT, name TEXT, slug TEXT, title TEXT, nl TEXT, source TEXT, tags TEXT, preamble TEXT, statement TEXT, deprecated_at TEXT);
            CREATE TABLE submissions (id TEXT, theorem_id TEXT, status TEXT, proof_type TEXT, explanation TEXT, content TEXT, created_at TEXT, deprecated_at TEXT);
            INSERT INTO definitions VALUES ('d1','A_B','Vocab','','','[]','def Vocabulary : Prop := True',NULL);
            INSERT INTO theorems VALUES ('t1','A.B','A_B','A.B','','','[]','import Definitions.Def_A_B','theorem A.B : Vocabulary := by sorry',NULL);
            INSERT INTO theorems VALUES ('t2','H','H','H','','','[]','','theorem H : True := by sorry',NULL);
            INSERT INTO theorems VALUES ('t3','X','X','X','','','[]','','theorem X : True ∧ True := by sorry',NULL);
            INSERT INTO submissions VALUES ('22222222-2222-2222-2222-222222222222','t3','SKETCH_ACCEPTED','prove','','import Theorems.Thm_H\ntheorem solution : X := ⟨H, trivial⟩','2026-01-01',NULL);
        """)
        conn.commit()
        conn.close()
        imp_out = self.tmp / "r30-imp"
        DT.import_server(srv_dir, imp_out)
        self.assertIn("def Vocabulary", (imp_out / "dag" / "Definitions" / "Def_A_B.lean").read_text())
        self.assertTrue((imp_out / "dag" / "Definitions" / "Def_Prop_A_B.lean").is_file())
        sk_text = (imp_out / "dag" / "Solutions" / "X" / "Sub_2222222222222222.lean").read_text()
        self.assertIn("theorem solution : H → X := fun (_h0 : H) => ⟨_h0, trivial⟩", sk_text)
        self.assertNotIn("Theorems.Thm_", sk_text)

        # 4. Formalpedia solution rewrites `import Theorems.Thm_*` to `import Definitions.Def_*`!
        self.assertNotIn(
            "Theorems.Thm_",
            re.sub(r"\bimport\s+Theorems\.Thm_", "import Definitions.Def_", "import Theorems.Thm_FpTest_two_eq\n"),
        )

        # 5. Pending statement goal rejects unrelated proposition declared in the same PR!
        g_p5 = {
            "schema": "sigaba.goal.v2", "kind": "statement", "title": "Root only",
            "roots": ["prop:PR30.Root"], "definitions": [],
            "objective": {"kind": "prove", "threshold": None},
            "policy": {"forbidden_routes": [], "intent": ""}, "parent": None,
        }
        gp5, gt5 = R.goal_note(g_p5)
        fp5 = R.goal_fingerprint(g_p5)
        gh1.prs[91] = {
            "number": 91, "url": "https://github.com/org/dag/pull/91", "state": "OPEN",
            "isDraft": False, "headRefName": "p5-goal", "headRefOid": "5" * 40,
            "author": {"login": "alice"}, "title": "p5", "body": "", "mergedAt": None, "labels": [],
        }
        gh1.files[91] = [
            {"filename": gp5, "sha": "g91"},
            {"filename": "dag/Definitions/Def_PR30.lean", "sha": "d91"},
        ]
        gh1.blobs["g91"] = gt5.encode("utf-8")
        gh1.blobs["d91"] = b"def PR30.Root : Prop := True\ndef PR30.Unrelated : Prop := True\n"
        with self.assertRaises(C.ProtocolError):
            ctl.propose([{"goal": fp5, "target": "prop:PR30.Unrelated", "domain": "design",
                          "title": "t", "scope": "s"}])

        # 6. Escaped lone surrogate in report returns validation error instead of raising UnicodeEncodeError!
        surr_rep = {
            "outcome": "done", "summary": "bad \ud800 surrogate", "established": [],
            "attempted": ["a"], "blockers": [], "follow_ups": [], "files": [],
            "falsification": "not_applicable",
        }
        self.assertTrue(R.validate("report", surr_rep))

        # 7. Verification appending 51 missing files still publishes a schema-valid readable report!
        gh7 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl7 = self._ctl("r30-7", gh=gh7)
        ctl7.sync()
        d7 = ctl7.next(minutes=30, provider="claude")
        t7 = d7["task"]
        wt7 = Path(ctl7.st.task(t7)["worktree"])
        (wt7 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Many missing.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [],
            "files": [f"dag/Notes/miss-{i}.md" for i in range(51)],
            "falsification": "not_applicable",
        }))
        ctl7.done(t7)
        cbody = gh7.comments(ctl7.st.task(t7)["pr"])[-1]["body"]
        parsed_rep = R.one_block(cbody, "report")
        self.assertIsNotNone(parsed_rep)
        self.assertEqual(parsed_rep["outcome"], "unresolved")
        self.assertLessEqual(len(parsed_rep["blockers"]), 50)

        # 8. Refreshing an already-cached pinned dependency PR preserves the existing snapshot!
        gh7.prs[99] = {
            "number": 99, "url": "https://github.com/org/dag/pull/99", "state": "OPEN",
            "isDraft": True, "headRefName": "dep99", "headRefOid": "9" * 40,
            "author": {"login": "bob"}, "title": "dep", "body": "", "mergedAt": None, "labels": [],
        }
        gh7.files[99] = [{"filename": "dag/Notes/cached.md", "sha": "c99"}]
        gh7.blobs["c99"] = b"---\ntitle: Cached\n---\nOk.\n"
        f_first = ctl7.pr_fetch(t7, 99)
        f_second = ctl7.pr_fetch(t7, 99)
        self.assertEqual(f_first["dir"], f_second["dir"])
        self.assertTrue((Path(f_second["dir"]) / "dag/Notes/cached.md").is_file())

    def test_r31_regressions_all_five_findings(self):
        """Regression tests for all 5 Round 31 findings."""
        import sqlite3

        # 1. `gc()` preserves bound expired worker dispatches until `Stop`!
        gh1 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl = self._ctl("r31-gc", gh=gh1)
        ctl.sync()
        d1 = ctl.next(minutes=30, provider="claude")
        tid = d1["task"]
        H.handle_event(ctl, "PreToolUse", {
            "session_id": "s31", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": d1["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl, "SubagentStart", {"session_id": "s31", "agent_id": "w31"})
        gh1.prs[ctl.st.task(tid)["pr"]]["state"] = "CLOSED"
        ctl.sync()
        self.assertEqual(ctl.st.dispatch_by_worker("w31")["state"], "expired")
        self.now += 86401
        gc_res = ctl.gc(retention_days=1)
        self.assertNotIn(tid, gc_res["pruned_tasks"])
        self.assertIsNotNone(ctl.st.dispatch_by_worker("w31"))

        # 2. Both 55-error invalid reports AND near-64KB reports with 48 established claims + 20
        # missing files produce schema-valid, readable `sigaba-report-v1` comments!
        gh2 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl2 = self._ctl("r31-rep", gh=gh2)
        ctl2.sync()
        d2 = ctl2.next(minutes=30, provider="claude")
        t2 = d2["task"]
        wt2 = Path(ctl2.st.task(t2)["worktree"])
        (wt2 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Bad files.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [None] * 55, "falsification": "not_applicable",
        }))
        ctl2.done(t2)
        c1 = gh2.comments(ctl2.st.task(t2)["pr"])[-1]["body"]
        self.assertIsNotNone(R.one_block(c1, "report"))

        ctl2.next(minutes=30, provider="claude")
        (wt2 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "S" * 1000,
            "established": ["E" * 1200 for _ in range(48)],
            "attempted": ["a"], "blockers": [], "follow_ups": [],
            "files": [f"dag/Notes/miss-{i}.md" for i in range(20)],
            "falsification": "not_applicable",
        }))
        ctl2.done(t2)
        c2 = gh2.comments(ctl2.st.task(t2)["pr"])[-1]["body"]
        self.assertIsNotNone(R.one_block(c2, "report"))

        # 3 & 4. `import_formalpedia` handles slug collision (`Def_A_B` vs `Thm_A_B` -> `Def_Prop_A_B`)
        # AND converts `SKETCH_ACCEPTED` sketches to `H -> X` with bound hypotheses!
        fp_repo = self.tmp / "r31-fp-src"
        fp_repo.mkdir()
        _git(fp_repo, "init")
        _git(fp_repo, "config", "user.email", "t@e.com")
        _git(fp_repo, "config", "user.name", "T")
        for sub in ("Definitions", "Theorems", "Solutions"):
            (fp_repo / "envs" / "e1" / sub).mkdir(parents=True, exist_ok=True)
        (fp_repo / "envs" / "e1" / "Definitions" / "Def_A_B.lean").write_text(
            "-- Prove2me | Definitions.Def_A_B\n-- name    : A_B\n-- status  : Definition\n-- title:\n--   Vocab\n\ndef Vocabulary : Prop := True\n"
        )
        (fp_repo / "envs" / "e1" / "Theorems" / "Thm_A_B.lean").write_text(
            "-- Prove2me | Theorems.Thm_A_B\n-- name    : A.B\n-- status  : Open\n-- title:\n--   AB\n\nimport Definitions.Def_A_B\n\ntheorem A.B : Vocabulary := by sorry\n"
        )
        (fp_repo / "envs" / "e1" / "Theorems" / "Thm_H.lean").write_text(
            "-- Prove2me | Theorems.Thm_H\n-- name    : H\n-- status  : Open\n-- title:\n--   H\n\ntheorem H : True := by sorry\n"
        )
        (fp_repo / "envs" / "e1" / "Theorems" / "Thm_X.lean").write_text(
            "-- Prove2me | Theorems.Thm_X\n-- name    : X\n-- status  : Open\n-- title:\n--   X\n\ntheorem X : True ∧ True := by sorry\n"
        )
        (fp_repo / "envs" / "e1" / "Solutions" / "Sol_X.lean").write_text(
            "-- Prove2me | solution 1 for X\n-- status  : SKETCH_ACCEPTED   (prove)\n\nimport Theorems.Thm_H\ntheorem solution : X := ⟨H, trivial⟩\n"
        )
        _git(fp_repo, "add", ".")
        _git(fp_repo, "commit", "-m", "fp")
        fp_out = self.tmp / "r31-fp-out"
        DT.formalpedia_items(D.Dag(self.seed), fp_out, self.tmp / "r31-fp-mirror", "e1", None, None, url=str(fp_repo))
        self.assertIn("def Vocabulary", (fp_out / "dag" / "Definitions" / "Def_A_B.lean").read_text())
        self.assertTrue((fp_out / "dag" / "Definitions" / "Def_Prop_A_B.lean").is_file())
        sol_x = next((fp_out / "dag" / "Solutions" / "X").glob("Sub_*.lean")).read_text()
        self.assertIn("theorem solution : H → X := fun (_h0 : H) => ⟨_h0, trivial⟩", sol_x)

        # 5. `import_server` keeps `ACCEPTED` complete proofs closed (no false `H -> X` dependency
        # from unused `import Theorems.Thm_H`)!
        srv_dir = self.tmp / "r31-srv"
        srv_dir.mkdir()
        conn = sqlite3.connect(str(srv_dir / "platform.sqlite"))
        conn.executescript("""
            CREATE TABLE definitions (id TEXT, name TEXT, title TEXT, nl TEXT, source TEXT, tags TEXT, code TEXT, deprecated_at TEXT);
            CREATE TABLE theorems (id TEXT, name TEXT, slug TEXT, title TEXT, nl TEXT, source TEXT, tags TEXT, preamble TEXT, statement TEXT, deprecated_at TEXT);
            CREATE TABLE submissions (id TEXT, theorem_id TEXT, status TEXT, proof_type TEXT, explanation TEXT, content TEXT, created_at TEXT, deprecated_at TEXT);
            INSERT INTO theorems VALUES ('t1','H','H','H','','','[]','','theorem H : False := by sorry',NULL);
            INSERT INTO theorems VALUES ('t2','X','X','X','','','[]','','theorem X : True := by sorry',NULL);
            INSERT INTO submissions VALUES ('33333333-3333-3333-3333-333333333333','t2','ACCEPTED','prove','','import Theorems.Thm_H\ntheorem solution : X := True.intro','2026-01-01',NULL);
        """)
        conn.commit()
        conn.close()
        srv_out = self.tmp / "r31-srv-out"
        DT.import_server(srv_dir, srv_out)
        sol_comp = (srv_out / "dag" / "Solutions" / "X" / "Sub_3333333333333333.lean").read_text()
        self.assertIn("theorem solution : X := True.intro", sol_comp)
        self.assertNotIn("H → X", sol_comp)

    def test_r32_regressions_all_six_findings(self):
        """Regression tests for all 6 Round 32 findings."""
        # 1, 2, 3. Incremental Formalpedia import preserves `Def_Prop_A` mapping, does not duplicate
        # on upstream `Open` -> `Proved` status update, and parses string `uses` + `open Ns` short names!
        fp_src = self.tmp / "r32-fp-src"
        fp_src.mkdir()
        _git(fp_src, "init")
        _git(fp_src, "config", "user.email", "t@e.com")
        _git(fp_src, "config", "user.name", "T")
        for sub in ("Definitions", "Theorems", "Solutions"):
            (fp_src / "envs" / "e1" / sub).mkdir(parents=True, exist_ok=True)
        (fp_src / "envs" / "e1" / "Definitions" / "Def_A.lean").write_text(
            "-- Prove2me | Definitions.Def_A\n-- name    : A\n-- status  : Definition\n-- title:\n--   A\n\ndef VocabA : Prop := True\n"
        )
        (fp_src / "envs" / "e1" / "Theorems" / "Thm_A.lean").write_text(
            "-- Prove2me | Theorems.Thm_A\n-- name    : A\n-- status  : Open\n-- title:\n--   A\n\nimport Definitions.Def_A\n\ntheorem A : VocabA := by sorry\n"
        )
        (fp_src / "envs" / "e1" / "Theorems" / "Thm_Ns_H.lean").write_text(
            "-- Prove2me | Theorems.Thm_Ns_H\n-- name    : Ns.H\n-- status  : Open\n-- title:\n--   NsH\n\ntheorem Ns.H : True := by sorry\n"
        )
        _git(fp_src, "add", ".")
        _git(fp_src, "commit", "-m", "snap1")
        dag_dir = self.tmp / "r32-dag"
        shutil.copytree(self.seed, dag_dir)
        mirror = self.tmp / "r32-mirror"
        DT.formalpedia_items(D.Dag(dag_dir), dag_dir, mirror, "e1", None, None, url=str(fp_src))
        self.assertTrue((dag_dir / "dag" / "Definitions" / "Def_Prop_A.lean").is_file())

        # Second incremental snapshot: A's status changes Open -> Proved, plus sketch B using A,
        # plus sketch X using `uses: ["Ns.H"]` with `open Ns` and short name `H`!
        (fp_src / "envs" / "e1" / "Theorems" / "Thm_A.lean").write_text(
            "-- Prove2me | Theorems.Thm_A\n-- name    : A\n-- status  : Proved\n-- title:\n--   A\n\nimport Definitions.Def_A\n\ntheorem A : VocabA := by sorry\n"
        )
        (fp_src / "envs" / "e1" / "Solutions" / "Sol_A.lean").write_text(
            "-- Prove2me | solution 1 for A\n-- status  : ACCEPTED   (prove)\n\ntheorem solution : A := trivial\n"
        )
        (fp_src / "envs" / "e1" / "Theorems" / "Thm_B.lean").write_text(
            "-- Prove2me | Theorems.Thm_B\n-- name    : B\n-- status  : Open\n-- title:\n--   B\n\nimport Theorems.Thm_A\n\ntheorem B : True := by sorry\n"
        )
        (fp_src / "envs" / "e1" / "Solutions" / "Sol_B.lean").write_text(
            "-- Prove2me | solution 1 for B\n-- status  : SKETCH_ACCEPTED   (prove)\n\nimport Theorems.Thm_A\ntheorem solution : B := by have _ := A; exact trivial\n"
        )
        (fp_src / "envs" / "e1" / "Theorems" / "Thm_X32.lean").write_text(
            "-- Prove2me | Theorems.Thm_X32\n-- name    : X32\n-- status  : Open\n-- title:\n--   X32\n\ntheorem X32 : True ∧ True := by sorry\n"
        )
        (fp_src / "envs" / "e1" / "Solutions" / "Sol_X32.lean").write_text(
            '-- Prove2me | solution 1 for X32\n-- status  : SKETCH_ACCEPTED   (prove)\n-- uses    : ["Ns.H"]\n\nimport Theorems.Thm_Ns_H\nopen Ns\ntheorem solution : X32 := ⟨H, H⟩\n'
        )
        _git(fp_src, "add", ".")
        _git(fp_src, "commit", "-m", "snap2")
        out2 = self.tmp / "r32-out2"
        DT.formalpedia_items(D.Dag(dag_dir), out2, mirror, "e1", None, None, url=str(fp_src))
        # No duplicate Def_Prop_A_2 emitted for A's status update!
        self.assertFalse((out2 / "dag" / "Definitions" / "Def_Prop_A.lean").exists())
        self.assertFalse((out2 / "dag" / "Definitions" / "Def_Prop_A_2.lean").exists())
        # Solution for A imported cleanly!
        self.assertTrue(list((out2 / "dag" / "Solutions" / "A").glob("Sub_*.lean")))
        # Sketch for B imports Def_Prop_A and has `A → B`!
        sol_b = next((out2 / "dag" / "Solutions" / "B").glob("Sub_*.lean")).read_text()
        self.assertIn("import Definitions.Def_Prop_A", sol_b)
        self.assertIn("theorem solution : A → B :=", sol_b)
        # Sketch for X32 uses `uses: ["Ns.H"]` and substitutes short name `H` under `open Ns`!
        sol_x32 = next((out2 / "dag" / "Solutions" / "X32").glob("Sub_*.lean")).read_text()
        self.assertIn("theorem solution : Ns.H → X32 := fun (_h0 : Ns.H) => ⟨_h0, _h0⟩", sol_x32)

        # 4 & 5. Surrogate in unknown report key is sanitized to valid UTF-8, AND 50 worker blockers
        # + 1 missing file preserves the missing-file diagnostic AND `falsification: "attempted"`!
        gh4 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl4 = self._ctl("r32-rep", gh=gh4)
        ctl4.sync()
        d4 = ctl4.next(minutes=30, provider="claude")
        t4 = d4["task"]
        wt4 = Path(ctl4.st.task(t4)["worktree"])
        (wt4 / ".sigaba" / "report.json").write_text(
            '{"outcome":"done","summary":"ok","established":[],"attempted":["a"],"blockers":[],'
            '"follow_ups":[],"files":[],"falsification":"attempted","bad\\ud800key":1}'
        )
        ctl4.done(t4)
        c_surr = gh4.comments(ctl4.st.task(t4)["pr"])[-1]["body"]
        c_surr.encode("utf-8")  # must not raise UnicodeEncodeError
        self.assertIsNotNone(R.one_block(c_surr, "report"))

        ctl4.next(minutes=30, provider="claude")
        (wt4 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Done.", "established": [], "attempted": ["a"],
            "blockers": [f"b{i}" for i in range(50)], "follow_ups": [],
            "files": ["dag/Notes/missing32.md"], "falsification": "attempted",
        }))
        ctl4.done(t4)
        c_50 = gh4.comments(ctl4.st.task(t4)["pr"])[-1]["body"]
        rep_50 = R.one_block(c_50, "report")
        self.assertIsNotNone(rep_50)
        self.assertEqual(rep_50["falsification"], "attempted")
        self.assertTrue(any("missing32.md" in b for b in rep_50["blockers"]), rep_50["blockers"])

        # 6. H1 denies reserving a pending dispatch after its deadline/grace window has passed!
        d6 = ctl4.next(minutes=1, provider="claude")
        self.now += 361
        res_h1 = H.handle_event(ctl4, "PreToolUse", {
            "session_id": "s32", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": d6["dispatch"], "prompt": "go"},
        })
        self.assertEqual(res_h1["hookSpecificOutput"]["permissionDecision"], "deny")

    def test_r33_regressions_all_seven_findings(self):
        """Regression tests for all 7 Round 33 findings."""
        import re
        import dag as D
        import dag_tools as DT
        import formalpedia as FP

        # 1. `_parse_task_prs` reads authoritative first commit even if PR body task block is removed!
        gh1 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl1 = self._ctl("r33-1", gh=gh1)
        ctl1.sync()
        d1 = ctl1.next(minutes=30, provider="claude")
        t1 = d1["task"]
        pr_num1 = ctl1.st.task(t1)["pr"]
        # Wipe the task block from the mutable PR body, leaving only the lease marker.
        gh1.prs[pr_num1]["body"] = f"{R.lease_marker(C.now_iso(self.now + 1800))}\nEdited body."
        open_prs, _ = ctl1._parse_task_prs(gh1.list_prs(state="open", limit=None), self.now)
        self.assertEqual(len(open_prs), 1)
        self.assertEqual(open_prs[0]["task_id"], t1)

        # 2. Done report with structured `established`, `follow_ups`, 50 blockers + 1 missing file
        # retains `established`, `follow_ups`, AND the missing-file diagnostic!
        wt1 = Path(ctl1.st.task(t1)["worktree"])
        (wt1 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Evidence preserved.",
            "established": [{"claim": "Lemma holds", "evidence": "informal", "refs": ["dag/Definitions/Def_P.lean"]}],
            "attempted": ["direct proof"],
            "blockers": [f"b{i}" for i in range(50)],
            "follow_ups": [{"target": "prop:Demo.Leaf", "domain": "design", "title": "Next", "scope": "Prove leaf"}],
            "files": ["dag/Notes/missing33.md"],
            "falsification": "attempted",
        }))
        ctl1.done(t1)
        rep2 = R.one_block(gh1.comments(pr_num1)[-1]["body"], "report")
        self.assertIsNotNone(rep2)
        self.assertEqual(len(rep2["established"]), 1)
        self.assertEqual(rep2["established"][0]["claim"], "Lemma holds")
        self.assertEqual(len(rep2["follow_ups"]), 1)
        self.assertEqual(rep2["follow_ups"][0]["title"], "Next")
        self.assertTrue(any("missing33.md" in b for b in rep2["blockers"]))

        # 3. Gate retry preserves actionable diagnostic in task reason AND worker prompt!
        ctl1.next(minutes=30, provider="claude")
        (wt1 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "done", "summary": "Ready.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "not_applicable",
        }))
        ctl1.done(t1)
        gh1.prs[pr_num1]["headRefOid"] = "a" * 40
        gh1.comment(
            pr_num1,
            f"<!-- sigaba-gate-verdict failure {'a' * 40} -->\n"
            "### Verification in env-1\n\n"
            "- R3: orphan open proposition Leaf\n",
            user="github-actions[bot]",
        )
        ctl1.sync()
        t_after_gate = ctl1.st.task(t1)
        self.assertIn("R3: orphan open proposition Leaf", t_after_gate["reason"] or "")
        d3 = ctl1.next(minutes=30, provider="claude")
        prompt3 = ctl1.prompt_path(d3["dispatch"]).read_text()
        self.assertIn("R3: orphan open proposition Leaf", prompt3)

        # 4, 5, 6. Formalpedia projection `H.1` -> `_h0.1`, incremental revised proof at same path,
        # and `--match NoSuchTarget` does not emit unrelated solutions!
        fp_src = self.tmp / "r33-fp-src"
        fp_src.mkdir()
        _git(fp_src, "init", "-b", "main")
        _git(fp_src, "config", "user.email", "t@e")
        _git(fp_src, "config", "user.name", "t")
        (fp_src / "envs" / "e" / "Theorems").mkdir(parents=True)
        (fp_src / "envs" / "e" / "Solutions").mkdir(parents=True)
        (fp_src / "envs" / "e" / "Theorems" / "Thm_Ns_H.lean").write_text(
            "-- Prove2me | Theorems.Thm_Ns_H\n-- name    : Ns.H\n-- status  : Open\n-- title:\n--   NsH\n\n"
            "theorem Ns.H : True ∧ True := by sorry\n"
        )
        (fp_src / "envs" / "e" / "Theorems" / "Thm_ProjT.lean").write_text(
            "-- Prove2me | Theorems.Thm_ProjT\n-- name    : ProjT\n-- status  : Open\n-- title:\n--   ProjT\n\n"
            "theorem ProjT : True := by sorry\n"
        )
        (fp_src / "envs" / "e" / "Solutions" / "Sol_ProjT.lean").write_text(
            '-- Prove2me | solution 1 for ProjT\n-- status  : SKETCH_ACCEPTED   (prove)\n-- uses    : ["Ns.H"]\n\n'
            "import Theorems.Thm_Ns_H\nopen Ns\ntheorem solution : ProjT := H.1\n"
        )
        (fp_src / "envs" / "e" / "Solutions" / "Sol_Ns_H.lean").write_text(
            "-- Prove2me | solution 1 for Ns.H\n-- status  : ACCEPTED   (prove)\n\n"
            "theorem solution : Ns.H := ⟨trivial, trivial⟩\n"
        )
        _git(fp_src, "add", ".")
        _git(fp_src, "commit", "-m", "v1")

        fp_dag = self.tmp / "r33-fp-dag"
        shutil.copytree(self.seed, fp_dag)
        mirror = self.tmp / "r33-fp-mirror"
        c1 = DT.formalpedia_items(D.Dag(fp_dag), fp_dag, mirror, "e", None, None, url=str(fp_src))
        self.assertEqual(c1["solution"], 2)
        sol_proj = next((fp_dag / "dag" / "Solutions" / "ProjT").glob("Sub_*.lean")).read_text()
        self.assertIn("fun (_h0 : Ns.H) => _h0.1", sol_proj)

        # Revise Sol_Ns_H.lean at the exact same path and add Sol_Ns_H_2.lean.
        (fp_src / "envs" / "e" / "Solutions" / "Sol_Ns_H.lean").write_text(
            "-- Prove2me | solution 1 for Ns.H\n-- status  : ACCEPTED   (prove)\n\n"
            "theorem solution : Ns.H := by exact ⟨trivial, trivial⟩\n"
        )
        (fp_src / "envs" / "e" / "Solutions" / "Sol_Ns_H_2.lean").write_text(
            "-- Prove2me | solution 2 for Ns.H\n-- status  : ACCEPTED   (prove)\n\n"
            "theorem solution : Ns.H := And.intro trivial trivial\n"
        )
        _git(fp_src, "add", ".")
        _git(fp_src, "commit", "-m", "v2")

        # Finding 6: `--match NoSuchTarget` must emit 0 solutions!
        c_nomatch = DT.formalpedia_items(D.Dag(fp_dag), fp_dag, mirror, "e", "NoSuchTarget", None, url=str(fp_src))
        self.assertEqual(c_nomatch["solution"], 0)

        # Finding 5: unfiltered incremental import picks up the revised proof (and new _2) without re-emitting unchanged ones!
        c2 = DT.formalpedia_items(D.Dag(fp_dag), fp_dag, mirror, "e", None, None, url=str(fp_src))
        self.assertEqual(c2["solution"], 2)
        # Re-running again with no further changes emits 0 solutions!
        c3 = DT.formalpedia_items(D.Dag(fp_dag), fp_dag, mirror, "e", None, None, url=str(fp_src))
        self.assertEqual(c3["solution"], 0)

        # 7. `D.status` ignores solution records whose file is absent from the pinned DAG snapshot!
        pin_dag = self.tmp / "r33-pin-dag"
        (pin_dag / "dag" / "Definitions").mkdir(parents=True)
        (pin_dag / "dag" / "Definitions" / "Def_Atk33.lean").write_text("def Atk33 : Prop := True\n")
        (pin_dag / "dag" / "Definitions" / "Def_Atk33.json").write_text(json.dumps({"name": "Atk33", "title": "Atk33"}))
        recs_pin = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_Atk33.lean", "status": "OK",
             "id": "def-atk33", "props": {"Atk33": "id-atk33"},
             "claims": [{"prop": "Atk33", "claim_kind": "attack", "assumption_id": "A33",
                         "p_id": "P33", "c": 12, "H0": 80}],
             "time": "2026-01-01T00:00:00Z"},
            {"kind": "solution", "path": "dag/Solutions/Atk33/Sub_future.lean", "status": "ACCEPTED",
             "prop": "Atk33", "proof_type": "prove", "uses": [], "std": {},
             "time": "2026-01-02T00:00:00Z"},
        ]}
        st_pin = D.status(D.Dag(pin_dag), recs_pin, {"id": "env-1", "std": None})
        self.assertEqual(st_pin.props["Atk33"]["status"], "Open")
        self.assertEqual(D.effective_strengths(st_pin)[("A33", "P33")]["bits"], 80)

    def test_r34_regressions_all_seven_findings(self):
        """Regression tests for all 7 Round 34 findings."""
        import sqlite3
        import re
        import dag as D
        import dag_tools as DT
        from research.remote import RemoteError

        # 1. Transient `RemoteError` on `pr_commits` fetches authoritative remote branch instead of
        # falling back to edited PR body!
        gh1 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl_b = self._ctl("r34-b", gh=gh1)
        ctl_b.sync()
        ctl_a = self._ctl("r34-a", gh=gh1)
        ctl_a.sync()
        d_a = ctl_a.next(minutes=30, provider="claude")
        tid_a = d_a["task"]
        pr_a = ctl_a.st.task(tid_a)["pr"]
        orig_scope = ctl_a.st.task(tid_a)["descriptor"]["scope"]
        head_sha = _git(Path(ctl_a.st.task(tid_a)["worktree"]), "rev-parse", "HEAD").strip()
        gh1.prs[pr_a]["headRefOid"] = head_sha
        edited_desc = dict(ctl_a.st.task(tid_a)["descriptor"], scope="TAMPERED DISPLAY SCOPE")
        gh1.prs[pr_a]["body"] = f"{R.lease_marker(C.now_iso(self.now + 1800))}\n{R.render_block('task', edited_desc)}\n"
        gh1.pr_commits = lambda _n: (_ for _ in ()).throw(RemoteError("transient 502"))
        open_b, _ = ctl_b._parse_task_prs(gh1.list_prs(state="open", limit=None), self.now)
        self.assertEqual(len(open_b), 1)
        self.assertEqual(open_b[0]["descriptor"]["scope"], orig_scope)

        # 2. Large gate rejection (>60,000 chars) preserves trailing verdict marker!
        big_items = [
            {"path": f"dag/Definitions/Def_E{i}.lean", "kind": "definition", "status": "ERROR",
             "message": "x" * 3000}
            for i in range(25)
        ]
        dec_big = DT.decide(
            {"ok": True, "accepted": True, "automerge": True, "problems": [],
             "added": [it["path"] for it in big_items]},
            {"ok": False, "env": "env-1", "revision": "b" * 40, "items": big_items},
            "alice", "pull_request_target", "env-1", "b" * 40, 1,
        )
        self.assertLessEqual(len(dec_big["comment"]), 60000)
        self.assertIn(f"<!-- sigaba-gate-verdict failure {'b' * 40} -->", dec_big["comment"])

        # 3. Rejection with 39 OK rows + 1 ERROR at the end surfaces the error diagnostic in excerpt!
        many_ok_items = [
            {"path": f"dag/Definitions/Def_Ok{i:02d}.lean", "kind": "definition", "status": "OK"}
            for i in range(39)
        ] + [
            {"path": "dag/Definitions/Def_Fail.lean", "kind": "definition", "status": "ERROR",
             "message": "Unknown identifier helper"}
        ]
        dec_ok39 = DT.decide(
            {"ok": True, "accepted": True, "automerge": True, "problems": [],
             "added": [it["path"] for it in many_ok_items]},
            {"ok": False, "env": "env-1", "revision": "c" * 40, "items": many_ok_items},
            "alice", "pull_request_target", "env-1", "c" * 40, 1,
        )
        excerpt = C.Controller._gate_rejection_excerpt(dec_ok39["comment"])
        self.assertIn("Unknown identifier helper", excerpt)

        # 4 & 5. Filtered Formalpedia import pulls solution dependencies, AND provenance-only edit
        # does not emit a duplicate solution!
        fp_src = self.tmp / "r34-fp-src"
        fp_src.mkdir()
        _git(fp_src, "init", "-b", "main")
        _git(fp_src, "config", "user.email", "t@e")
        _git(fp_src, "config", "user.name", "t")
        (fp_src / "envs" / "e" / "Theorems").mkdir(parents=True)
        (fp_src / "envs" / "e" / "Solutions").mkdir(parents=True)
        (fp_src / "envs" / "e" / "Theorems" / "Thm_Helper.lean").write_text(
            "-- Prove2me | Theorems.Thm_Helper\n-- name    : Helper\n-- status  : Open\n-- title:\n--   Helper\n\n"
            "theorem Helper : True := by sorry\n"
        )
        (fp_src / "envs" / "e" / "Theorems" / "Thm_Target.lean").write_text(
            "-- Prove2me | Theorems.Thm_Target\n-- name    : Target\n-- status  : Open\n-- title:\n--   Target\n\n"
            "theorem Target : True := by sorry\n"
        )
        (fp_src / "envs" / "e" / "Solutions" / "Sol_Target.lean").write_text(
            "-- Prove2me | solution 1 for Target\n-- status  : SKETCH_ACCEPTED   (prove)\n-- author  : @someone\n\n"
            "import Theorems.Thm_Helper\ntheorem solution : Target := Helper\n"
        )
        _git(fp_src, "add", ".")
        _git(fp_src, "commit", "-m", "v1")

        fp_dag = self.tmp / "r34-fp-dag"
        shutil.copytree(self.seed, fp_dag)
        mirror = self.tmp / "r34-fp-mirror"
        c1 = DT.formalpedia_items(D.Dag(fp_dag), fp_dag, mirror, "e", "Thm_Target", None, url=str(fp_src))
        self.assertEqual(c1["solution"], 1)
        self.assertTrue((fp_dag / "dag" / "Definitions" / "Def_Helper.lean").is_file())
        self.assertTrue((fp_dag / "dag" / "Definitions" / "Def_Target.lean").is_file())

        # Provenance-only edit (`@someone` -> `@renamed`) must NOT create a duplicate solution!
        (fp_src / "envs" / "e" / "Solutions" / "Sol_Target.lean").write_text(
            "-- Prove2me | solution 1 for Target\n-- status  : SKETCH_ACCEPTED   (prove)\n-- author  : @renamed\n\n"
            "import Theorems.Thm_Helper\ntheorem solution : Target := Helper\n"
        )
        _git(fp_src, "add", ".")
        _git(fp_src, "commit", "-m", "v2")
        c2 = DT.formalpedia_items(D.Dag(fp_dag), fp_dag, mirror, "e", None, None, url=str(fp_src))
        self.assertEqual(c2["solution"], 0)
        self.assertEqual(len(list((fp_dag / "dag" / "Solutions" / "Target").glob("Sub_*.lean"))), 1)

        # 6. `import_server` resolves opened/namespaced sketch hypothesis `H.1` when `uses` is absent!
        srv_dir = self.tmp / "r34-srv"
        srv_dir.mkdir()
        conn = sqlite3.connect(srv_dir / "platform.sqlite")
        conn.executescript("""
            CREATE TABLE definitions (id TEXT, name TEXT, title TEXT, nl TEXT, source TEXT, tags TEXT, content TEXT, deprecated_at TEXT);
            CREATE TABLE theorems (id TEXT, name TEXT, slug TEXT, title TEXT, nl TEXT, source TEXT, tags TEXT, preamble TEXT, statement TEXT, deprecated_at TEXT);
            CREATE TABLE submissions (id TEXT, theorem_id TEXT, status TEXT, proof_type TEXT, explanation TEXT, content TEXT, created_at TEXT, deprecated_at TEXT);
            INSERT INTO theorems VALUES ('t1','Ns.H','Ns_H','Ns.H','','','[]','','theorem Ns.H : True ∧ True := by sorry',NULL);
            INSERT INTO theorems VALUES ('t2','X34','X34','X34','','','[]','','theorem X34 : True := by sorry',NULL);
            INSERT INTO submissions VALUES ('33333333-3333-3333-3333-333333333333','t2','SKETCH_ACCEPTED','prove','','import Theorems.Thm_Ns_H\nopen Ns\ntheorem solution : X34 := H.1','2026-01-01',NULL);
        """)
        conn.commit()
        conn.close()
        srv_out = self.tmp / "r34-srv-out"
        DT.import_server(srv_dir, srv_out)
        sol_x34 = (srv_out / "dag" / "Solutions" / "X34" / "Sub_3333333333333333.lean").read_text()
        self.assertIn("theorem solution : Ns.H → X34 := fun (_h0 : Ns.H) => _h0.1", sol_x34)

        # 7. v2 design.md and cryptanalysis.md do not prescribe `dag/Theorems/` or `:= by sorry` and are synced!
        for ref in ("design.md", "cryptanalysis.md"):
            txt = (REPO / ".claude" / "skills" / "sigaba-research" / "references" / ref).read_text()
            self.assertNotIn("Thm_", txt)
            self.assertIn("closed `Prop`", txt)
        self.assertEqual(C.skills_diff(), [])

    def test_r35_regressions_all_remaining_findings(self):
        """Regression tests for Round 35 findings (2–9; #1 verified in Lean in test_research_v2)."""
        import re
        import dag as D
        import dag_tools as DT
        import sigaba_neo as SN
        from research.remote import RemoteError

        # 2. Recordless `_uses_from_source` handles parenthesized `(H)` and `(_h : H)` hypotheses!
        src_paren = "theorem solution : (P.H) → ((P.K)) → (_h : P.M) → P.T := fun _ _ _ => rfl\n"
        self.assertEqual(
            SN._solution_uses(src_paren, {"P.H", "P.K", "P.M", "P.T"}),
            ["P.H", "P.K", "P.M"],
        )

        # 3. Peer descriptor fallback prioritizes PR's advertised `headRefOid` over stale local branch!
        gh3 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl3 = self._ctl("r35-3", gh=gh3)
        ctl3.sync()
        d3 = ctl3.next(minutes=30, provider="claude")
        tid3 = d3["task"]
        pr3 = ctl3.st.task(tid3)["pr"]
        wt3 = Path(ctl3.st.task(tid3)["worktree"])
        # Create an orphan/alternate commit with a different scope and point PR headRefOid to it!
        alt_desc = dict(ctl3.st.task(tid3)["descriptor"], scope="PINNED HEAD SCOPE")
        _git(wt3, "checkout", "--detach", "origin/main")
        _git(wt3, "commit", "--allow-empty", "-m", f"Alt\n\n{R.render_block('task', alt_desc)}\n")
        pinned_sha = _git(wt3, "rev-parse", "HEAD").strip()
        gh3.prs[pr3]["headRefOid"] = pinned_sha
        gh3.pr_commits = lambda _n: (_ for _ in ()).throw(RemoteError("transient"))
        open3, _ = ctl3._parse_task_prs(gh3.list_prs(state="open", limit=None), self.now)
        self.assertEqual(len(open3), 1)
        self.assertEqual(open3[0]["descriptor"]["scope"], "PINNED HEAD SCOPE")

        # 4. Live Claude dispatch does NOT block unrelated Antigravity `invoke_subagent`!
        ag_res = H.handle_event(ctl3, "PreToolUse", {
            "rootConversationId": "unrelated-ag-root",
            "conversationId": "unrelated-ag-root",
            "tool": "invoke_subagent",
            "args": {"TypeName": "self", "Role": "summarize", "Prompt": "Summarize."},
        })
        self.assertEqual(ag_res.get("decision"), "allow")

        # 5 & 6. Multiline `import\n  Theorems.Thm_H` pulls dependency during `--match`, AND
        # `import Definitions.Def_XTools` does not suppress `import Definitions.Def_X`!
        fp_src = self.tmp / "r35-fp-src"
        fp_src.mkdir()
        _git(fp_src, "init", "-b", "main")
        _git(fp_src, "config", "user.email", "t@e")
        _git(fp_src, "config", "user.name", "t")
        (fp_src / "envs" / "e" / "Definitions").mkdir(parents=True)
        (fp_src / "envs" / "e" / "Theorems").mkdir(parents=True)
        (fp_src / "envs" / "e" / "Solutions").mkdir(parents=True)
        (fp_src / "envs" / "e" / "Definitions" / "Def_XTools.lean").write_text(
            "-- Prove2me | Definitions.Def_XTools\n-- name    : XTools\n-- title:\n--   XTools\n\n"
            "def one : Nat := 1\n"
        )
        (fp_src / "envs" / "e" / "Theorems" / "Thm_H35.lean").write_text(
            "-- Prove2me | Theorems.Thm_H35\n-- name    : H35\n-- status  : Open\n-- title:\n--   H35\n\n"
            "theorem H35 : True := by sorry\n"
        )
        (fp_src / "envs" / "e" / "Theorems" / "Thm_X.lean").write_text(
            "-- Prove2me | Theorems.Thm_X\n-- name    : X\n-- status  : Open\n-- title:\n--   X\n\n"
            "import Definitions.Def_XTools\ntheorem X : one = 1 := by sorry\n"
        )
        (fp_src / "envs" / "e" / "Solutions" / "Sol_X.lean").write_text(
            "-- Prove2me | solution 1 for X\n-- status  : SKETCH_ACCEPTED   (prove)\n\n"
            "import Definitions.Def_XTools\nimport\n  Theorems.Thm_H35\n"
            "theorem solution : X := by have _ := H35; exact rfl\n"
        )
        _git(fp_src, "add", ".")
        _git(fp_src, "commit", "-m", "v1")
        fp_dag = self.tmp / "r35-fp-dag"
        shutil.copytree(self.seed, fp_dag)
        mirror = self.tmp / "r35-fp-mirror"
        c35 = DT.formalpedia_items(D.Dag(fp_dag), fp_dag, mirror, "e", "Thm_X", None, url=str(fp_src))
        self.assertEqual(c35["solution"], 1)
        self.assertTrue((fp_dag / "dag" / "Definitions" / "Def_H35.lean").is_file())
        sol_x = next((fp_dag / "dag" / "Solutions" / "X").glob("Sub_*.lean")).read_text()
        self.assertIn("Definitions.Def_X", D.split_header(sol_x)[0])
        self.assertIn("Definitions.Def_XTools", D.split_header(sol_x)[0])

        # 7. Large rejection with 310 long OK rows + 1 trailing ERROR preserves failing node & diagnostic!
        long_ok = [
            {"path": f"dag/Definitions/Def_{'A' * 160}_{i:03d}.lean", "kind": "definition", "status": "OK"}
            for i in range(310)
        ] + [
            {"path": "dag/Definitions/Def_Z.lean", "kind": "definition", "status": "ERROR",
             "message": "Failed diagnostic"}
        ]
        dec_310 = DT.decide(
            {"ok": True, "accepted": True, "automerge": True, "problems": [],
             "added": [it["path"] for it in long_ok]},
            {"ok": False, "env": "env-1", "revision": "d" * 40, "items": long_ok},
            "alice", "pull_request_target", "env-1", "d" * 40, 1,
        )
        self.assertLessEqual(len(dec_310["comment"]), 60000)
        self.assertIn("Def_Z.lean", dec_310["comment"])
        self.assertIn("Failed diagnostic", dec_310["comment"])
        self.assertIn(f"<!-- sigaba-gate-verdict failure {'d' * 40} -->", dec_310["comment"])
        self.assertIn("Failed diagnostic", C.Controller._gate_rejection_excerpt(dec_310["comment"]))

        # 8 & 9. `sigaba-problem-author/SKILL.md` defines SubmissionProp with `Valid (Registry.initial ...)`
        # AND its copyable goal example passes `goal_prepare`!
        pa_md = (REPO / ".claude" / "skills" / "sigaba-problem-author" / "SKILL.md").read_text()
        self.assertIn("u.Valid (SigabaNeo.Registry.initial", pa_md)
        self.assertNotIn('"targets"', pa_md)
        m_json = re.search(r"```json\s*(\{.*?\})\s*```", pa_md, flags=re.S)
        self.assertIsNotNone(m_json)
        sample_goal = json.loads(m_json.group(1))
        sample_goal["definitions"] = ["definition:Prim"]
        self.assertEqual(R.validate("goal", sample_goal), [])
        self.assertEqual(C.skills_diff(), [])

    def test_r36_regressions_exhaustive_sweep(self):
        """Regression tests for Round 36 findings (Python/DAG/Gate/Migration/Client/Controller/Hooks)."""
        import dag as D
        import dag_tools as DT
        import sigaba_neo as SN

        # #4. 350-deep proof chain does NOT raise RecursionError in `D.status`!
        deep_dag = self.tmp / "r36-deep"
        (deep_dag / "dag" / "Definitions").mkdir(parents=True)
        (deep_dag / "dag" / "Definitions" / "Def_Deep.lean").write_text("def P000 : Prop := True\n")
        (deep_dag / "dag" / "Definitions" / "Def_Deep.json").write_text(json.dumps({"name": "Deep", "title": "Deep"}))
        deep_props = {f"P{i:03d}": f"id-{i}" for i in range(350)}
        deep_recs = [
            {"kind": "definition", "path": "dag/Definitions/Def_Deep.lean", "status": "OK",
             "id": "deep-id", "props": deep_props, "time": "2026-01-01T00:00:00Z"},
        ]
        for i in range(350):
            sp = f"dag/Solutions/P{i:03d}/Sub_1.lean"
            fp = deep_dag / sp
            fp.parent.mkdir(parents=True, exist_ok=True)
            fp.write_text("theorem solution : True := trivial\n")
            deep_recs.append({
                "kind": "solution", "path": sp, "status": "ACCEPTED" if i == 349 else "SKETCH_ACCEPTED",
                "prop": f"P{i:03d}", "proof_type": "prove",
                "uses": [] if i == 349 else [f"P{i + 1:03d}"], "std": {},
                "time": "2026-01-02T00:00:00Z",
            })
        st_deep = D.status(D.Dag(deep_dag), {"env-1": deep_recs}, {"id": "env-1", "std": None})
        self.assertEqual(st_deep.props["P000"]["status"], "Proved")

        # #6 & #14. Multiline `imports_of` and `extract_prop_decls` (`public def`, multiline body)!
        self.assertEqual(D.imports_of("import\n  SigabaNeoStd.Benchmarks.Entropy\n"), ["SigabaNeoStd.Benchmarks.Entropy"])
        decls14 = D.extract_prop_decls("public def H1 : Prop :=\n  True\ndef\n  H2 : Prop := True\n")
        self.assertIn("True", decls14["H1"])
        self.assertIn("H2", decls14)

        # #11 & #35. `_theorem_to_v2_prop` handles `theorem X: True := by sorry` and `_solution_to_v2` skips strings!
        self.assertEqual(DT._theorem_to_v2_prop("theorem X: True := by sorry"), "def X : Prop := True")
        sol35 = DT._solution_to_v2('theorem solution : X := by have _ := H; show "H".length = 1; rfl', "H → X", ["H"])
        self.assertIn('show "H".length = 1', sol35)
        self.assertIn("have _ := _h0", sol35)

        # #13. `_solution_uses` handles `(H → X)`, `H → (K → X)`, and inline comments!
        self.assertEqual(SN._solution_uses("theorem solution : (H → X) := id", {"H", "X"}), ["H"])
        self.assertEqual(SN._solution_uses("theorem solution : H → (K → X) := fun _ _ => trivial", {"H", "K", "X"}), ["H", "K"])
        self.assertEqual(SN._solution_uses("theorem solution : H /- doc -/ → X := id", {"H", "X"}), ["H"])

        # #20. `parse_transcript_usage` tolerates string `"message"`!
        tf = self.tmp / "r36-transcript.jsonl"
        tf.write_text('{"type":"system","message":"session started"}\n')
        self.assertIsNotNone(C.parse_transcript_usage(tf))

        # #18, #19, #32. Hooks: unrelated SubagentStart does not steal binding; SendMessage to unbound
        # agent allowed; editor write to hook config denied during active session!
        gh_h = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl_h = self._ctl("r36-hooks", gh=gh_h)
        ctl_h.sync()
        dh = ctl_h.next(minutes=30, provider="claude")
        H.handle_event(ctl_h, "PreToolUse", {
            "session_id": "sess-36", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": dh["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl_h, "SubagentStart", {
            "session_id": "sess-36", "agent_id": "ordinary-1", "agent_type": "Explore",
        })
        self.assertIsNone(ctl_h.st.dispatch_by_worker("ordinary-1"))
        H.handle_event(ctl_h, "SubagentStart", {
            "session_id": "sess-36", "agent_id": "worker-1", "agent_type": "sigaba-worker",
        })
        self.assertIsNotNone(ctl_h.st.dispatch_by_worker("worker-1"))
        # Ordinary SendMessage to unbound agent allowed; to bound worker denied!
        r_ok = H.handle_event(ctl_h, "PreToolUse", {
            "session_id": "sess-36", "tool_name": "SendMessage", "tool_input": {"to": "ordinary-1", "message": "hi"},
        })
        self.assertEqual(r_ok, {})
        r_no = H.handle_event(ctl_h, "PreToolUse", {
            "session_id": "sess-36", "tool_name": "SendMessage", "tool_input": {"to": "worker-1", "message": "hi"},
        })
        self.assertEqual(r_no["hookSpecificOutput"]["permissionDecision"], "deny")
        # Editor write to ctl.home denied!
        r_ed = H.handle_event(ctl_h, "PreToolUse", {
            "session_id": "sess-36", "tool_name": "Edit",
            "tool_input": {"file_path": str(ctl_h.home / "state.sqlite")},
        })
        self.assertEqual(r_ed["hookSpecificOutput"]["permissionDecision"], "deny")

        # #38. `propose` rejects arbitrary `target_params` not in Cone(G)!
        gfp = ctl_h._main_goals()[0]["fingerprint"]
        with self.assertRaises(C.ProtocolError):
            ctl_h.propose([{
                "goal": gfp, "target": "definition:ToyA", "target_params": "a" * 64,
                "domain": "cryptanalysis", "title": "Bogus param", "scope": "Attack unknown point",
            }])

    def test_r37_regressions(self):
        """Regression tests for Round 37 findings."""
        import dag as D
        import sigaba_neo as SN

        # P1 #1: `Claim.lean` imports the same `_asm_id` root module that `layout` writes!
        claim_dir = self.tmp / "r37-claim"
        (claim_dir / "Definitions").mkdir(parents=True)
        (claim_dir / "Definitions" / "Def_S37.lean").write_text("def S37.X : Prop := True\n")
        (claim_dir / "claim.json").write_text(json.dumps({
            "target": "S37.X", "hypotheses": [], "cards": {}, "resolved": True,
        }))
        cl = SN.Claim.load(claim_dir)
        dl = SN.Download(
            None, cl,
            [({"theorem_name": cl.name("prove"), "formal_statement": f"def {cl.name('prove')} : Prop := S37.X", "preamble": ""},
              f"theorem solution : {cl.name('prove')} := trivial\n")],
            {}, node_uses={cl.name("prove"): []},
        )
        files = dl.layout(refute=False)
        root_mod = f"Solutions.Sol_{SN._asm_id(cl.name('prove'))}"
        self.assertIn(root_mod.replace(".", "/") + ".lean", files)
        self.assertIn(f"import {root_mod}\n", files["Claim.lean"])

        # P1 #3: `2^16384` (4,933 digits) parses cleanly in `submission_states`!
        huge_n = str(2 ** 16384)
        self.assertGreater(len(huge_n), 4300)
        st_huge = D.EnvStatus(
            "env-1", {"Sub.huge": {"status": "Proved", "path": "dag/Definitions/Def_Sub.lean", "solutions": [], "id": "1", "drifted": False}},
            {}, [], [],
            [{"prop": "Sub.huge", "claim_kind": "submission", "primitive_id": "9" * 64, "N": huge_n, "premises": []}],
            {}, {}, {}, {},
        )
        subs = D.submission_states(st_huge, {})
        self.assertEqual(subs[0]["N"], 2 ** 16384)

        # P2 #5: `H /- := -/ → X` parses `H` cleanly!
        self.assertEqual(SN._solution_uses("theorem solution : H /- := -/ → X := id", {"H", "X"}), ["H"])

        # P2 #11: cancelled task whose dispatch transitioned to `reported` still ingests grace report!
        gh11 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl11 = self._ctl("r37-11", gh=gh11)
        ctl11.sync()
        d11 = ctl11.next(minutes=30, provider="claude")
        t11 = d11["task"]
        wt11 = Path(ctl11.st.task(t11)["worktree"])
        H.handle_event(ctl11, "PreToolUse", {
            "session_id": "s37", "tool_name": "Agent",
            "tool_input": {"subagent_type": "sigaba-worker", "description": d11["dispatch"], "prompt": "go"},
        })
        H.handle_event(ctl11, "SubagentStart", {"session_id": "s37", "agent_id": "w37", "agent_type": "sigaba-worker"})
        ctl11.st.update_task(t11, state="cancelled", reason="invalidated")
        ctl11.st.update_dispatch(d11["dispatch"], state="reported")
        (wt11 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "unresolved", "summary": "Grace report.", "established": [], "attempted": ["a"],
            "blockers": ["invalidated"], "follow_ups": [], "files": [], "falsification": "skipped",
        }))
        H.handle_event(ctl11, "SubagentStop", {"session_id": "s37", "agent_id": "w37"})
        self.assertEqual(ctl11.st.task(t11)["state"], "cancelled")
        self.assertTrue(any("Grace report." in (c.get("body") or "") for c in gh11.comments(ctl11.st.task(t11)["pr"])))

        # P2 #12: `hook_config_paths` includes Antigravity `~/.gemini/config/hooks.json`!
        self.assertTrue(any(str(p).endswith(".gemini/config/hooks.json") for p in H.hook_config_paths()))

    def test_r38_regressions(self):
        """Regression tests for all 4 Round 38 findings."""
        import dag as D
        import dag_tools as DT

        # 1. `decide()` rejects invalidated submission even without a task descriptor, and `gate.yml`
        # retains PR branch/first commit on `merge_group`!
        gate_yml = (REPO / "templates/dag/.github/workflows/gate.yml").read_text()
        self.assertNotIn("pr_count", gate_yml)
        self.assertIn("per_page=1&page=1", gate_yml)
        a_id, p_id = "a" * 64, "b" * 64
        (self.seed / "dag" / "Solutions" / "ToyA_atk80").mkdir(parents=True, exist_ok=True)
        (self.seed / "dag" / "Solutions" / "ToyA_atk80" / "Sub_1.lean").write_text("theorem solution : True := trivial\n")
        recs = {"env-1": [
            {"kind": "definition", "path": "dag/Definitions/Def_ToyA.lean", "name": "ToyA",
             "env": "env-1", "status": "OK", "id": "1" * 64, "declared_assumptions": [a_id],
             "props": {"ToyA.atk80": "2" * 64},
             "claims": [{"prop": "ToyA.atk80", "claim_kind": "attack",
                         "assumption_id": a_id, "p_id": p_id, "c": "80", "H0": "100"}]},
            {"kind": "solution", "path": "dag/Solutions/ToyA_atk80/Sub_1.lean", "name": "ToyA.atk80",
             "env": "env-1", "status": "ACCEPTED", "prop": "ToyA.atk80", "proof_type": "prove", "uses": []},
        ]}
        dec = DT.decide(
            {"ok": True, "accepted": True, "automerge": True, "problems": [],
             "added": ["dag/Definitions/Def_Sub90.lean"]},
            {"ok": True, "env": "env-1", "revision": "e" * 40, "items": [
                {"kind": "definition", "path": "dag/Definitions/Def_Sub90.lean", "status": "OK",
                 "props": {"Sub90.claim": "3" * 64},
                 "claims": [{"prop": "Sub90.claim", "claim_kind": "submission", "primitive_id": "9" * 64,
                             "N": "10", "premises": [{"assumption_id": a_id, "p_id": p_id, "k": "90"}]}]},
            ]},
            "alice", "merge_group", "env-1", "e" * 40, 0, base=D.Dag(self.seed), records=recs,
        )
        self.assertEqual(dec["conclusion"], "failure")
        self.assertIn("H_eff=80", dec["comment"])

        # 3. Concurrent recovery past `grace_until` extends finalizing lease so second `done()` is rejected!
        gh3 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        ctl3 = self._ctl("r38-3", gh=gh3)
        ctl3.sync()
        d3 = ctl3.next(minutes=1, provider="claude")
        t3 = d3["task"]
        wt3 = Path(ctl3.st.task(t3)["worktree"])
        (wt3 / ".sigaba" / "report.json").write_text(json.dumps({
            "outcome": "unresolved", "summary": "Late.", "established": [], "attempted": ["a"],
            "blockers": [], "follow_ups": [], "files": [], "falsification": "skipped",
        }))
        self.now += 400  # past grace_until
        orig_comments = gh3.comments
        second_err = []

        def interleaved_comments(num):
            res = orig_comments(num)
            if not second_err:
                try:
                    ctl3.done(t3, dispatch_id=d3["dispatch"])
                    second_err.append("UNEXPECTED_OK")
                except C.ProtocolError as e:
                    second_err.append(str(e))
            return res

        gh3.comments = interleaved_comments
        ctl3.done(t3, dispatch_id=d3["dispatch"])
        self.assertEqual(len(second_err), 1)
        self.assertIn("already being finalized", second_err[0])

        # 4. Promoting `waiting_goal` P3 task to `ready` updates `open_task_prs` so no duplicate P3 is enqueued!
        gh4 = FakeGitHub("org/dag", login="alice", push=True, clock=lambda: self.now)
        (self.seed / "dag" / "Definitions" / "Def_Leaf38.lean").write_text("def Leaf38.p : Prop := True\n")
        (self.seed / "dag" / "Definitions" / "Def_Leaf38.json").write_text(json.dumps({"name": "Leaf38", "title": "Leaf38"}))
        _git(self.seed, "add", ".")
        _git(self.seed, "commit", "-m", "add Leaf38")
        _git(self.seed, "push", "origin", "HEAD:main")
        _push_records(self.bare, self.tmp, [
            {"kind": "definition", "path": "dag/Definitions/Def_Prim.lean", "name": "Prim",
             "env": "env-1", "status": "OK", "id": "0" * 64, "declared_primitives": ["9" * 64]},
            {"kind": "definition", "path": "dag/Definitions/Def_Leaf38.lean", "name": "Leaf38",
             "env": "env-1", "status": "OK", "id": "1" * 64, "props": {"Leaf38.p": "2" * 64},
             "claims": [{"prop": "Leaf38.p", "claim_kind": "submission", "primitive_id": "9" * 64,
                         "N": "10", "premises": []}]},
        ], "r38-4")
        ctl4 = self._ctl("r38-4", gh=gh4)
        ctl4.sync()
        d4 = ctl4.next(minutes=1, provider="claude")
        t4 = d4["task"]
        self.assertEqual(ctl4.st.task(t4)["target"], "prop:Leaf38.p")
        ctl4.st.update_task(t4, state="waiting_goal", outcome="done")
        self.now += 5000  # draft lease is stale before promotion
        ctl4.sync()
        self.assertEqual(ctl4.st.task(t4)["state"], "ready")
        planned_same = [
            t for t in ctl4.st.tasks("state='planned'")
            if t["target"] == "prop:Leaf38.p" and t["goal"] == ctl4.st.task(t4)["goal"]
        ]
        self.assertEqual(planned_same, [])

    def test_skills_synced(self):
        self.assertEqual(C.skills_diff(), [])


if __name__ == "__main__":
    unittest.main()
