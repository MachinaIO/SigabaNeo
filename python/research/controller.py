"""The research controller v2 (docs/RESEARCH_PROTOCOL_V2.md): deterministic local state, worktrees,
Git/GitHub publishing, verification, continuous loop task generation (P1–P5), attack-driven
invalidation and redesign, 12-hour no-improvement auto-stop, and multi-machine coordination via
GitHub as the single source of truth. Never spawns a model process."""

from __future__ import annotations

import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import time
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Callable

import dag as D
import dag_tools as T

from . import providers as P
from . import records as R
from .remote import Git, GitHub, RemoteError, run
from .state import State

CORE = Path(__file__).resolve().parents[2]
INBOX = ".sigaba"
PASS = ("OK", "ACCEPTED", "SKETCH_ACCEPTED")
STALL_SECONDS = 12 * 3600
MAX_GATE_RETRIES = 3


def _clean_utf8(s: object) -> str:
    return str(s).encode("utf-8", errors="replace").decode("utf-8")


_EVIDENCE_KINDS = ("verified", "sketch", "informal", "heuristic", "literature")
_FOLLOWUP_DOMAINS = ("design", "cryptanalysis")


def _clean_established(items, max_items: int = 50, claim_len: int = 1000) -> list[dict]:
    out: list[dict] = []
    for x in (items or []):
        if not isinstance(x, dict):
            continue
        ev = x.get("evidence")
        if ev not in _EVIDENCE_KINDS or x.get("claim") is None:
            continue
        refs = [_clean_utf8(r)[:300] for r in (x.get("refs") or []) if isinstance(r, str)][:20]
        out.append({"claim": _clean_utf8(x["claim"])[:claim_len], "evidence": ev, "refs": refs})
        if len(out) >= max_items:
            break
    return out


def _clean_follow_ups(items, max_items: int = 20, scope_len: int = 2000) -> list[dict]:
    out: list[dict] = []
    for x in (items or []):
        if not isinstance(x, dict):
            continue
        dom = x.get("domain")
        if dom not in _FOLLOWUP_DOMAINS or not x.get("target") or not x.get("title"):
            continue
        out.append({
            "target": _clean_utf8(x["target"])[:300],
            "domain": dom,
            "title": _clean_utf8(x["title"])[:200],
            "scope": _clean_utf8(x.get("scope") or "")[:scope_len],
        })
        if len(out) >= max_items:
            break
    return out


def _sanitize_report(report: dict) -> dict:
    """Guarantee a report dict passes `R.validate('report', ...)` (including valid UTF-8 and
    the `MAX_BLOCK` publishable size cap) before posting it to GitHub."""
    if not R.validate("report", report):
        return report
    outcome = report.get("outcome") if report.get("outcome") in R.OUTCOMES else "unresolved"
    fals = report.get("falsification") if report.get("falsification") in (
        "attempted", "not_applicable", "skipped"
    ) else "skipped"
    raw_blockers = [_clean_utf8(b)[:1000] for b in (report.get("blockers") or []) if b is not None]
    raw_attempted = [_clean_utf8(x)[:1000] for x in (report.get("attempted") or []) if isinstance(x, str)]
    raw_files = [_clean_utf8(x)[:300] for x in (report.get("files") or []) if isinstance(x, str)]
    summary_full = _clean_utf8(report.get("summary") or "Worker finished without a valid report.")
    for (s_lim, est_n, est_len, att_n, att_len, blk_n, blk_len, fu_n, fu_len, f_n) in (
        (20000, 50, 1000, 50, 1000, 50, 1000, 20, 2000, 200),
        (4000, 20, 300, 20, 200, 50, 300, 10, 500, 50),
        (1000, 10, 200, 10, 150, 20, 200, 5, 250, 20),
    ):
        cand = {
            "outcome": outcome,
            "summary": summary_full[:s_lim],
            "established": _clean_established(report.get("established"), est_n, est_len),
            "attempted": [x[:att_len] for x in raw_attempted[:att_n]],
            "blockers": [b[:blk_len] for b in raw_blockers[:blk_n]],
            "follow_ups": _clean_follow_ups(report.get("follow_ups"), fu_n, fu_len),
            "files": raw_files[:f_n],
            "falsification": fals,
        }
        if not R.validate("report", cand):
            return cand
    return {
        "outcome": outcome,
        "summary": summary_full[:500],
        "established": [],
        "attempted": [],
        "blockers": [b[:200] for b in raw_blockers[:10]],
        "follow_ups": [],
        "files": [],
        "falsification": fals,
    }


def _safe_worktree_dag_file(wt: Path, rel: str) -> Path | None:
    """Validate that `rel` is a canonical relative DAG node path with no `..`, no symlinks along
    the path inside `wt`, and resolves strictly within `wt`."""
    if not isinstance(rel, str) or not rel:
        return None
    p = Path(rel)
    if p.is_absolute() or ".." in p.parts or p.as_posix() != rel or D.classify(rel) is None:
        return None
    wt_res = wt.resolve()
    cur = wt_res
    for part in p.parts:
        cur = cur / part
        if cur.is_symlink():
            return None
    try:
        res = cur.resolve()
        res.relative_to(wt_res)
    except ValueError:
        return None
    return res


def _pr_label_names(pr: dict) -> set[str]:
    return {l["name"] if isinstance(l, dict) else str(l) for l in (pr.get("labels") or [])}
DEFAULT_DISPATCH_MINUTES = 30
DEFAULT_GRACE_SECONDS = 300
DEFAULT_MAX_PARALLEL = 3
MAX_PROPOSALS = 6


class ProtocolError(Exception):
    """A malformed request or a protocol rule violation (exit 2)."""


class VerificationError(Exception):
    """Local verification failed (exit 5)."""


def now_iso(t: float) -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))


def parse_iso(s: str | None) -> float | None:
    if not s:
        return None
    try:
        dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.timestamp()
    except ValueError:
        return None


def default_verifier(base: Path, new: Path, records: Path | None, out: Path) -> dict:
    """Run `dag_verify.py verify` of this core."""
    args = [sys.executable, str(CORE / "python" / "dag_verify.py"), "verify", "--dag", str(base),
            "--new", str(new), "--out", str(out), "--workdir", str(out / "ws")]
    if records is not None and records.is_dir():
        args += ["--records", str(records)]
    run(args, check=False)
    p = out / "result.json"
    if not p.exists():
        raise VerificationError(f"the verifier wrote no result (see {out})")
    return json.loads(p.read_text())


def parse_transcript_usage(path: Path | None) -> dict | None:
    """Extract token usage (including prompt-cache reads) from a provider transcript JSONL file."""
    if path is None or not path.is_file():
        return None
    inp = out = cache_read = cache_create = 0
    codex_total: dict | None = None
    codex_delta_in = codex_delta_cached = codex_delta_out = 0
    try:
        for line in path.read_text(errors="replace").splitlines():
            if not line.strip():
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError:
                continue
            # Handle Codex `token_count` events (`payload.info.total_token_usage` / `last_token_usage`).
            payload = obj.get("payload")
            if isinstance(payload, dict) and payload.get("type") == "token_count":
                info = payload.get("info")
                if isinstance(info, dict):
                    tot = info.get("total_token_usage")
                    if isinstance(tot, dict):
                        codex_total = tot
                    else:
                        last = info.get("last_token_usage")
                        if isinstance(last, dict):
                            t_in = int(last.get("input_tokens") or 0)
                            t_cached = int(last.get("cached_input_tokens") or 0)
                            codex_delta_in += max(0, t_in - t_cached)
                            codex_delta_cached += t_cached
                            codex_delta_out += int(last.get("output_tokens") or 0)
                continue
            # Handle Claude Code / Antigravity usage shapes (tolerate non-dict `message` / `usage`).
            msg_val = obj.get("message")
            u = obj.get("usage") or (msg_val.get("usage") if isinstance(msg_val, dict) else None)
            if isinstance(u, dict):
                inp += int(u.get("input_tokens") or u.get("prompt_tokens") or 0)
                out += int(u.get("output_tokens") or u.get("completion_tokens") or 0)
                cache_read += int(u.get("cache_read_input_tokens") or u.get("cached_tokens") or 0)
                cache_create += int(u.get("cache_creation_input_tokens") or 0)
    except (OSError, ValueError, TypeError):
        return None
    if codex_total is not None:
        t_in = int(codex_total.get("input_tokens") or 0)
        t_cached = int(codex_total.get("cached_input_tokens") or 0)
        inp += max(0, t_in - t_cached)
        cache_read += t_cached
        out += int(codex_total.get("output_tokens") or 0)
    else:
        inp += codex_delta_in
        cache_read += codex_delta_cached
        out += codex_delta_out
    total_in = inp + cache_read + cache_create
    hit_rate = round(cache_read / total_in, 4) if total_in > 0 else 0.0
    return {
        "input_tokens": inp,
        "output_tokens": out,
        "cache_read_tokens": cache_read,
        "cache_creation_tokens": cache_create,
        "cache_hit_rate": hit_rate,
    }


@dataclass
class Controller:
    home: Path
    repo: str
    gh: object = None
    clock: Callable[[], float] = time.time
    verifier: Callable = default_verifier
    remote_url: Callable[[str], str] = lambda repo: f"https://github.com/{repo}.git"
    _state: State | None = field(default=None, repr=False)

    def __post_init__(self):
        self.home = Path(self.home).expanduser().resolve()
        if not re.fullmatch(r"[\w.-]+/[\w.-]+", self.repo):
            raise ProtocolError(f"not a repository owner/name: {self.repo}")
        if self.gh is None:
            self.gh = GitHub(self.repo)

    # -- layout ----------------------------------------------------------------------------------
    @property
    def key(self) -> str:
        return "github.com__" + self.repo.replace("/", "__")

    @property
    def st(self) -> State:
        if self._state is None:
            self._state = State(self.home / "state" / "research.sqlite")
        return self._state

    def path(self, *parts: str) -> Path:
        p = self.home.joinpath(*parts).resolve()
        if p != self.home and self.home not in p.parents:
            raise ProtocolError(f"{p} is outside {self.home}")
        return p

    @property
    def clone(self) -> Path:
        return self.path("repositories", self.key)

    @property
    def base(self) -> Path:
        return self.path("bases", self.key)

    @property
    def records(self) -> Path:
        return self.path("records", self.key)

    def prompt_path(self, dispatch_id: str) -> Path:
        d = self.path("state", "prompts")
        d.mkdir(parents=True, exist_ok=True)
        return d / f"{dispatch_id}.md"

    def max_parallel(self) -> int:
        return int(self.st.get("max_parallel", DEFAULT_MAX_PARALLEL))

    # -- repositories ----------------------------------------------------------------------------
    def ensure_clone(self, fetch: bool = True) -> Git:
        g = Git(self.clone)
        if not (self.clone / ".git").exists():
            self.clone.parent.mkdir(parents=True, exist_ok=True)
            run(["git", "clone", "--no-checkout", self.remote_url(self.repo), str(self.clone)])
        if fetch:
            g("fetch", "origin", "main", "--prune")
            g("fetch", "origin", "records", check=False)
        return g

    def update_base(self, fetch: bool = True) -> Path:
        g = self.ensure_clone(fetch=fetch)
        if not (self.base / ".git").exists():
            self.base.parent.mkdir(parents=True, exist_ok=True)
            g("worktree", "add", "--detach", str(self.base), "origin/main")
        else:
            Git(self.base)("checkout", "--detach", "origin/main")
        return self.base

    def update_records(self) -> Path | None:
        g = self.ensure_clone(fetch=False)
        if g("rev-parse", "--verify", "origin/records", check=False).strip():
            if not (self.records / ".git").exists():
                self.records.parent.mkdir(parents=True, exist_ok=True)
                g("worktree", "add", "--detach", str(self.records), "origin/records")
            else:
                Git(self.records)("checkout", "--detach", "origin/records")
            return self.records
        return None

    def ensure_push_remote(self) -> tuple[str, str]:
        g = self.ensure_clone(fetch=False)
        if self.gh.can_push():
            return "origin", ""
        fork = self.gh.ensure_fork()
        owner = fork.split("/")[0]
        if not g("remote", "get-url", "fork", check=False).strip():
            g("remote", "add", "fork", self.remote_url(fork))
        return "fork", f"{owner}:"

    def _exclude_inbox(self, wt: Path) -> None:
        g = Git(wt)
        excl = Path(g("rev-parse", "--git-path", "info/exclude").strip())
        if not excl.is_absolute():
            excl = (wt / excl).resolve()
        excl.parent.mkdir(parents=True, exist_ok=True)
        text = excl.read_text() if excl.exists() else ""
        if f"/{INBOX}/" not in text:
            excl.write_text(text + ("" if text.endswith("\n") or not text else "\n") + f"/{INBOX}/\n")

    def ensure_worktree(self, task_id: str, descriptor: dict) -> tuple[Path, str]:
        branch = f"research/{task_id}"
        wt = self.path("worktrees", self.key, task_id)
        is_new = not wt.exists()
        g = self.ensure_clone(fetch=is_new)
        if is_new:
            self.update_base(fetch=False)
            try:
                self.update_records()
            except RemoteError:
                pass
            wt.parent.mkdir(parents=True, exist_ok=True)
            if g("rev-parse", "--verify", f"refs/heads/{branch}", check=False).strip():
                g("worktree", "add", str(wt), branch)
            else:
                g("worktree", "add", "-b", branch, str(wt), "origin/main")
                # First commit carries the immutable `sigaba-task-v2` descriptor (R1).
                gw = Git(wt)
                msg = (f"Task {task_id[:8]}: {descriptor['title']}\n\n"
                       f"{R.render_block('task', descriptor)}\n")
                gw("commit", "--allow-empty", "-m", msg)
        self._exclude_inbox(wt)
        (wt / INBOX).mkdir(parents=True, exist_ok=True)
        self.path("scratch", task_id).mkdir(parents=True, exist_ok=True)
        return wt, branch

    # -- doctor ----------------------------------------------------------------------------------
    def doctor(self) -> dict:
        checks: dict[str, object] = {}
        checks["git"] = bool(shutil.which("git"))
        checks["gh"] = bool(shutil.which("gh"))
        try:
            checks["login"] = self.gh.login()
            checks["can_push"] = self.gh.can_push()
        except RemoteError as e:
            checks["github_error"] = str(e)
        checks["core_built"] = (CORE / ".lake" / "build" / "lib" / "lean" / "SigabaNeo" / "Platform.olean").exists()
        from research import hooks as H
        hooks_ok = False
        for cfg in H.hook_config_paths():
            try:
                if cfg.is_file() and "sigaba_research.py" in cfg.read_text(encoding="utf-8", errors="ignore"):
                    hooks_ok = True
                    break
            except OSError:
                pass
        checks["hooks_installed"] = hooks_ok
        checks["paused"] = bool(self.st.get("paused", False))
        checks["ok"] = bool(
            checks["git"] and checks["gh"] and "github_error" not in checks
            and checks["core_built"] and checks["hooks_installed"]
        )
        return checks

    # -- goals -----------------------------------------------------------------------------------
    def _env_and_status(self) -> tuple[D.Dag, dict, D.EnvStatus, dict]:
        dag = D.Dag(self.base)
        env = dag.environment() or {"id": "local", "std": None}
        recs = D.read_records(self.records if self.records.is_dir() else None)
        st = D.status(dag, recs, env)
        h_eff = D.effective_strengths(st)
        return dag, env, st, h_eff

    def _main_goals(self) -> list[dict]:
        if not (self.base / "dag").is_dir():
            return []
        dag = D.Dag(self.base)
        out = []
        for n in dag.by_kind("note"):
            if "research-goal" not in n.meta.get("tags", []):
                continue
            if RR_probs := R.goal_note_problems(n.path, n.text):
                continue
            goal = R.one_block(D.front_matter(n.text)[1], "goal")
            if goal:
                out.append({"fingerprint": R.goal_fingerprint(goal), "note": n.name,
                            "path": n.path, "goal": goal})
        return sorted(out, key=lambda g: g["fingerprint"])

    def goal(self, fp: str) -> dict | None:
        return next((g for g in self._main_goals() if g["fingerprint"] == fp or
                     g["fingerprint"].startswith(fp)), None)

    def _pending_goals(self) -> list[dict]:
        out = []
        for pr in self.gh.list_prs(state="open", limit=None):
            if R.TASK_BRANCH.fullmatch(pr.get("headRefName") or ""):
                continue
            pr_files = self.gh.pr_files(pr["number"])
            added_defs: set[str] = set()
            added_props: set[str] = set()
            goal_entries: list[dict] = []
            for f in pr_files:
                fn = f.get("filename", "")
                if fn.startswith("dag/Definitions/Def_") and fn.endswith(".lean"):
                    dname = fn.removeprefix("dag/Definitions/Def_").removesuffix(".lean")
                    added_defs.add(f"definition:{dname}")
                    try:
                        dtext = self.gh.blob(f["sha"]).decode("utf-8")
                        added_props.update(f"prop:{p}" for p in D.extract_prop_decls(dtext))
                    except Exception:
                        pass
                elif fn.startswith("dag/Notes/goal-") and fn.endswith(".md"):
                    try:
                        text = self.gh.blob(f["sha"]).decode("utf-8")
                        _, body = D.front_matter(text)
                    except (UnicodeDecodeError, ValueError, Exception):
                        continue
                    goal = R.one_block(body, "goal")
                    if goal:
                        goal_entries.append({"fingerprint": R.goal_fingerprint(goal), "pr": pr["number"],
                                             "url": pr["url"], "goal": goal})
            for ge in goal_entries:
                ge["added_targets"] = added_defs | added_props
                out.append(ge)
        return out

    def goals_list(self) -> dict:
        if not (self.base / ".git").exists():
            self.update_base()
            self.update_records()
        dag, env, st, h_eff = self._env_and_status()
        items = []
        for g in self._main_goals():
            cone = D.goal_cone(dag, st, g["goal"], h_eff)
            items.append({
                "fingerprint": g["fingerprint"],
                "title": g["goal"]["title"],
                "kind": g["goal"]["kind"],
                "objective": g["goal"]["objective"],
                "best_cost": cone["best_cost"],
                "active_roots": cone["active_roots"],
                "invalidated_roots": cone["invalidated_roots"],
                "leaves": cone["leaves"],
            })
        return {"env": env["id"], "goals": items, "pending": self._pending_goals()}

    def goals_show(self, fp: str) -> dict:
        if not (self.base / ".git").exists():
            self.update_base()
            self.update_records()
        g = self.goal(fp)
        if g is None:
            raise ProtocolError(f"no goal matching `{fp}` on main")
        dag, env, st, h_eff = self._env_and_status()
        cone = D.goal_cone(dag, st, g["goal"], h_eff)
        tasks = self.st.tasks("repo=? AND goal=?", self.repo, g["fingerprint"])
        return {
            "fingerprint": g["fingerprint"],
            "note": g["note"],
            "goal": g["goal"],
            "cone": cone,
            "effective_strengths": {f"{a}:{p}": v for (a, p), v in sorted(h_eff.items())},
            "tasks": [{"task_id": t["task_id"], "state": t["state"], "domain": t["domain"],
                       "target": t["target"], "pr": t["pr"], "title": t["descriptor"]["title"]}
                      for t in tasks],
        }

    def goal_prepare(self, contract: dict, out_dir: Path | None = None,
                     distinct: str | None = None) -> dict:
        contract = dict(contract)
        contract.setdefault("schema", "sigaba.goal.v2")
        contract.setdefault("roots", [])
        contract.setdefault("definitions", [])
        contract.setdefault("policy", {})
        contract.setdefault("parent", None)
        if probs := R.validate("goal", contract):
            raise ProtocolError("invalid goal contract: " + "; ".join(probs))
        path, text = R.goal_note(contract)
        if probs := R.goal_note_problems(path, text):
            raise ProtocolError("invalid goal note: " + "; ".join(probs))
        fp = R.goal_fingerprint(contract)
        if (self.base / ".git").exists():
            if existing := self.goal(fp):
                return {"status": "existing", "fingerprint": fp, "note": existing["note"]}
            nodes = set(contract["roots"]) | set(contract["definitions"])
            for other in self._main_goals():
                other_nodes = set(other["goal"].get("roots", [])) | set(other["goal"].get("definitions", []))
                if nodes & other_nodes and contract.get("parent") != other["fingerprint"] and not distinct:
                    raise ProtocolError(
                        f"overlaps existing goal {other['fingerprint'][:12]}; set `parent` or pass --distinct")
        dest = Path(out_dir).resolve() if out_dir else self.path("authoring", R.new_uuid())
        note_path = dest / path
        note_path.parent.mkdir(parents=True, exist_ok=True)
        note_path.write_text(text)
        if distinct:
            (dest / "distinct.txt").write_text(distinct + "\n")
        return {"status": "prepared", "fingerprint": fp, "dir": str(dest), "note": path}

    def goal_review(self, bundle_dir: Path) -> dict:
        bundle_dir = Path(bundle_dir).resolve()
        if not (bundle_dir / "dag").is_dir():
            raise ProtocolError(f"no dag/ directory in {bundle_dir}")
        self.update_base()
        self.update_records()
        digest = R.bundle_digest(bundle_dir)
        files = sorted(str(p.relative_to(bundle_dir)) for p in (bundle_dir / "dag").rglob("*") if p.is_file())
        adds_defs = any(f.startswith("dag/Definitions/") and f.endswith(".lean") for f in files)
        # Check if this is a child goal (has parent) with no new definitions: lightweight registration!
        goal_notes = [f for f in files if f.startswith("dag/Notes/goal-") and f.endswith(".md")]
        is_child = False
        if len(goal_notes) == 1:
            g = R.one_block(D.front_matter((bundle_dir / goal_notes[0]).read_text())[1], "goal")
            is_child = bool(g and g.get("parent"))
        needs_independent_review = adds_defs or not is_child
        rows = [{"filename": f, "status": "added", "type": "blob", "mode": "100644",
                 "size": (bundle_dir / f).stat().st_size} for f in files]
        pre = T.precheck(D.Dag(self.base), rows, bundle_dir, self.gh.login(),
                         permission="admin", records_dir=self.records if self.records.is_dir() else None)
        ver_ok = True
        ver = None
        if pre["ok"]:
            out = bundle_dir / ".verify"
            shutil.rmtree(out, ignore_errors=True)
            new_dir = out / "new"
            work_dir = out / "work"
            for f in files:
                dst = new_dir / f
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(bundle_dir / f, dst)
            ver = self.verifier(self.base, new_dir, self.records if self.records.is_dir() else None, work_dir)
            ver_ok = bool(ver.get("ok"))
            if ver_ok and pre.get("goals"):
                dag_base = D.Dag(self.base)
                env_obj = dag_base.environment() or {"id": "local", "std": None}
                recs_obj = D.read_records(self.records if self.records.is_dir() else None)
                g_probs = T.gate_goal_problems(dag_base, recs_obj, env_obj, pre["goals"], ver)
                if g_probs:
                    ver_ok = False
                    pre = dict(pre, problems=list(pre["problems"]) + g_probs)
        ok = bool(pre["ok"] and ver_ok)
        info = {
            "ok": ok,
            "digest": digest,
            "adds_definitions": adds_defs,
            "lightweight_child": is_child and not adds_defs,
            "needs_independent_review": needs_independent_review,
            "precheck_problems": pre["problems"],
            "files": files,
        }
        (bundle_dir / "review.json").write_text(json.dumps(info, indent=1) + "\n")
        (bundle_dir / "review.md").write_text(
            f"# Goal review\n\nDigest: `{digest}`\nPassed: `{ok}`\n"
            f"Adds definitions: `{adds_defs}`\nLightweight child goal: `{info['lightweight_child']}`\n"
        )
        return info

    def goal_register(self, bundle_dir: Path) -> dict:
        bundle_dir = Path(bundle_dir).resolve()
        rp = bundle_dir / "review.json"
        if not rp.exists():
            raise ProtocolError("run `goal review --dir ...` first")
        rev = json.loads(rp.read_text())
        if not rev.get("ok"):
            raise ProtocolError("last `goal review` did not pass")
        if R.bundle_digest(bundle_dir) != rev["digest"]:
            raise ProtocolError("bundle bytes changed since last passing `goal review`")
        self.update_base()
        branch = f"admin/goal-{rev['digest'][:12]}"
        wt = self.path("worktrees", self.key, f"goal-{rev['digest'][:12]}")
        g = self.ensure_clone(fetch=False)
        if wt.exists():
            g("worktree", "remove", "--force", str(wt), check=False)
        g("branch", "-D", branch, check=False)
        g("worktree", "add", "-b", branch, str(wt), "origin/main")
        for f in rev["files"]:
            dst = wt / f
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(bundle_dir / f, dst)
        gw = Git(wt)
        gw("add", *rev["files"])
        gw("commit", "-m", f"Register research goal ({rev['digest'][:12]})")
        remote, prefix = self.ensure_push_remote()
        gw("push", "-u", remote, branch)
        pr = self.gh.create_pr(f"{prefix}{branch}", f"Register research goal ({rev['digest'][:12]})",
                               f"Administrative goal registration.\n\nDigest: `{rev['digest']}`", draft=False)
        return {"pr": pr["number"], "url": pr["url"], "digest": rev["digest"]}

    # -- sync (continuous loop + invalidation + multi-machine coordination) ----------------------
    def _pr_task_descriptor(self, pr: dict, branch_tid: str) -> dict | None:
        """Read the authoritative task descriptor from the PR's first commit (Protocol §4.1),
        falling back to local/fetched git refs when `gh.pr_commits` fails or is empty, and to the
        PR body only when no commit history exists and no commit lookup error occurred. Cross-check
        `task_id` against the branch."""
        desc = None
        has_commits = False
        commits_err = False
        if hasattr(self.gh, "pr_commits"):
            try:
                commits = self.gh.pr_commits(pr["number"])
            except RemoteError:
                commits = []
                commits_err = True
            if commits:
                has_commits = True
                c0 = commits[0]
                msg = (c0.get("commit") or {}).get("message") if isinstance(c0.get("commit"), dict) else None
                if msg is None:
                    msg = c0.get("message") or ""
                desc = R.one_block(msg, "task")
        if not has_commits and (self.base / ".git").exists():
            branch = pr.get("headRefName") or ""
            head_oid = pr.get("headRefOid") or ""
            g = Git(self.base)
            base_ref = "origin/main" if g("rev-parse", "--verify", "origin/main", check=False).strip() else "HEAD"

            def _try_ref(ref: str) -> bool:
                nonlocal has_commits, desc
                if not ref or not g("rev-parse", "--verify", ref, check=False).strip():
                    return False
                revs = g("rev-list", "--reverse", f"{base_ref}..{ref}", check=False).splitlines()
                if revs:
                    has_commits = True
                    msg = g("log", "-1", "--format=%B", revs[0], check=False)
                    desc = R.one_block(msg, "task")
                    return True
                return False

            if head_oid:
                if not _try_ref(head_oid):
                    for fetch_spec in (head_oid, branch):
                        if not fetch_spec:
                            continue
                        g("fetch", "--quiet", "origin", fetch_spec, check=False)
                        if g("rev-parse", "--verify", "FETCH_HEAD", check=False).strip() == head_oid:
                            if _try_ref("FETCH_HEAD"):
                                break
            else:
                for ref in (f"refs/heads/{branch}", f"refs/remotes/origin/{branch}"):
                    if _try_ref(ref):
                        break
                if not has_commits and commits_err and branch:
                    g("fetch", "--quiet", "origin", branch, check=False)
                    _try_ref("FETCH_HEAD")
        if not has_commits:
            if commits_err:
                return None
            desc = R.one_block(pr.get("body") or "", "task")
        if not desc or desc.get("task_id") != branch_tid:
            return None
        return desc

    def _parse_task_prs(self, all_prs: list[dict], now: float) -> tuple[list[dict], list[dict]]:
        """Parse open and closed task PRs from GitHub (across all machines): descriptor, lease, reports."""
        open_out: list[dict] = []
        closed_out: list[dict] = []
        for pr in all_prs:
            bm = R.TASK_BRANCH.fullmatch(pr.get("headRefName") or "")
            if not bm:
                continue
            desc = self._pr_task_descriptor(pr, bm.group(1))
            if not desc:
                continue
            is_open = pr.get("state") == "OPEN"
            lease_times: list[float] = []
            if is_open:
                lm = R.LEASE_MARKER.findall(pr.get("body") or "")
                lease_times = [t for s in lm if (t := parse_iso(s)) is not None]
            reports = []
            for c in self.gh.comments(pr["number"]):
                cbody = c.get("body") or ""
                if is_open:
                    for s in R.LEASE_MARKER.findall(cbody):
                        if (t := parse_iso(s)) is not None:
                            lease_times.append(t)
                rb = R.one_block(cbody, "report")
                if rb:
                    m_at = self.REPORT_AT_RE.search(cbody)
                    rep_ts = parse_iso(m_at.group(1)) if m_at else None
                    if rep_ts is None:
                        rep_ts = parse_iso(c.get("created_at") or c.get("createdAt"))
                    reports.append({"report": rb, "created_at": c.get("created_at"), "ts": rep_ts})
            active_until = max(lease_times) if lease_times else None
            stale = bool(is_open and pr.get("isDraft") and active_until is not None and now >= active_until)
            rec = {
                "pr": pr["number"],
                "url": pr["url"],
                "state": pr.get("state"),
                "task_id": desc["task_id"],
                "is_draft": bool(pr.get("isDraft")),
                "active_until": active_until,
                "stale": stale,
                "descriptor": desc,
                "reports": reports,
                "author": (pr.get("author") or {}).get("login"),
            }
            (open_out if is_open else closed_out).append(rec)
        return open_out, closed_out

    def _collect_shared_attempts(self, open_prs: list[dict], closed_prs: list[dict],
                                 dag: D.Dag) -> dict[tuple, list[dict]]:
        """Aggregate `sigaba-report-v1` attempts across open & closed task PRs and merged
        `research-summary` notes on `main`, keyed by `(goal, target, target_params)`."""
        by_key: dict[tuple, list[dict]] = {}
        seen_tasks: set[str] = set()
        for p in (*open_prs, *closed_prs):
            d = p["descriptor"]
            k = (d["goal"], d["target"], d.get("target_params"))
            for r in p["reports"]:
                by_key.setdefault(k, []).append(r["report"])
                seen_tasks.add(d["task_id"])
        for n in dag.by_kind("note"):
            if "research-summary" not in (n.meta.get("tags") or []):
                continue
            body = D.front_matter(n.text)[1]
            sb = R.one_block(body, "summary")
            if not sb or sb.get("task_id") in seen_tasks:
                continue
            prose = body.split("```", 1)[0].strip()
            refs = [r for r in (n.meta.get("refs") or []) if not r.startswith("note:goal-")]
            entry = {
                "outcome": sb.get("outcome", "done"),
                "summary": prose,
                "task_id": sb.get("task_id"),
                "source": "merged_summary",
            }
            for ref in refs:
                by_key.setdefault((sb["goal"], ref, None), []).append(entry)
        return by_key

    def _update_stall_timer(self, timers: dict, key: str, current_record: str, now: float,
                            shared_since: float | None = None) -> bool:
        """Track the 12-hour no-improvement timer per `(goal, target, target_params)`.
        Uses `shared_since` (derived from GitHub records/timestamps) when available so all machines
        agree on when the last improvement occurred. Returns True if stalled (>= 12h)."""
        cur = timers.get(key)
        if cur is None or cur.get("record") != current_record:
            since = shared_since if shared_since is not None else now
            timers[key] = {"record": current_record, "since": since}
            return (now - since) >= STALL_SECONDS
        if shared_since is not None and shared_since > float(cur["since"]):
            cur["since"] = shared_since
        return (now - float(cur["since"])) >= STALL_SECONDS

    @staticmethod
    def _is_gate_rejection_comment(body: str) -> bool:
        if "<!-- sigaba-gate-verdict success -->" in body:
            return False
        if "<!-- sigaba-gate-verdict failure -->" in body:
            return True
        return bool(re.search(
            r"(?m)(^###\s*(?:Precheck failed|Research gate checks failed|Not accepted|The verifier)|"
            r"^\|\s*`(?:CE|WA|SORRY|FAILED|LINT|DUPLICATE|ERROR)`\s*\||"
            r"^R[1-4]:)",
            body,
        ))

    GATE_BOT_LOGINS = {"github-actions[bot]", "sigaba-gate[bot]"}
    VERDICT_RE = re.compile(r"<!--\s*sigaba-gate-verdict\s+(success|failure)(?:\s+([0-9a-f]{40}))?\s*-->")
    REPORT_AT_RE = re.compile(r"<!--\s*sigaba-report-at\s+(\S+)\s*-->")

    @staticmethod
    def _gate_rejection_excerpt(body: str, limit: int = 1500) -> str:
        cleaned = re.sub(r"<!--.*?-->", "", body, flags=re.S)
        parts: list[str] = []
        # 1. Research gate failures (`### Research gate checks failed`).
        m_rg = re.search(r"(?m)^### Research gate checks failed\b.*", cleaned)
        if m_rg:
            rg_sec = cleaned[m_rg.start():].strip()
            parts.append(rg_sec)
        # 2. Failing item diagnostic `<details>` blocks.
        for dm in re.finditer(
            r"<details>\s*<summary>\s*<code>([^<]+)</code>\s*</summary>\s*```[^\n]*\n(.*?)```\s*</details>",
            cleaned, flags=re.S,
        ):
            parts.append(f"{dm.group(1)}: {dm.group(2).strip()}")
        # 3. Non-passing status table rows (skip passing OK / ACCEPTED / SKETCH_ACCEPTED rows).
        bad_rows = [
            ln.strip() for ln in cleaned.splitlines()
            if ln.lstrip().startswith("| `")
            and not re.match(r"^\|\s*`(?:OK|ACCEPTED|SKETCH_ACCEPTED)`\s*\|", ln.lstrip())
        ]
        if bad_rows:
            parts.append("\n".join(bad_rows))
        if parts:
            return "\n\n".join(parts).strip()[:limit]
        lines = [ln.rstrip() for ln in cleaned.splitlines() if ln.strip()]
        text = "\n".join(lines).strip()
        return text[:limit] if text else body.splitlines()[0][:limit]

    def _fresh_gate_rejection(self, pr_num: int, pr: dict) -> str | None:
        """Return the gate rejection reason ONLY if `pr` has a fresh, bot-authenticated gate
        verdict for its current head revision."""
        if pr.get("state") != "OPEN" or pr.get("isDraft"):
            return None
        labels = _pr_label_names(pr)
        if "not-accepted" in labels:
            return "gate: author not-accepted"
        comments = self.gh.comments(pr_num)
        last_rep = -1
        for i, c in enumerate(comments):
            if "<!-- sigaba-report " in (c.get("body") or ""):
                last_rep = i
        head_oid = pr.get("headRefOid")
        for c in reversed(comments[last_rep + 1:]):
            cb = (c.get("body") or "").strip()
            if not cb or "<!-- sigaba-lease " in cb:
                continue
            author = (c.get("user") or {}).get("login") or ""
            if author not in self.GATE_BOT_LOGINS:
                continue
            m = self.VERDICT_RE.search(cb)
            if m:
                verdict, rev_sha = m.group(1), m.group(2)
                if head_oid and rev_sha != head_oid:
                    continue
                if verdict == "success":
                    return None
                return self._gate_rejection_excerpt(cb)
            if head_oid:
                shas = re.findall(r"\b[0-9a-f]{40}\b", cb)
                if head_oid not in shas:
                    continue
            if self._is_gate_rejection_comment(cb):
                return self._gate_rejection_excerpt(cb)
        return None

    def _reconcile_abandoned_dispatches(self, now: float) -> list[str]:
        """Reconcile dispatches past their grace window (including `expired` dispatches from
        explicit `stop()` whose `SubagentStop` hook never arrived):
        - Unbound (`pending`/`spawning`/unbound `expired`) dispatches are marked `done`.
        - Bound dispatches whose task is still `running` (with no newer active dispatch) and whose
          worktree already has `report.json` are recovered via `done(keep_expired_binding=True)`.
        - Bound dispatches without a report transition to `expired` (preserving H4 hook denial
          until `SubagentStop`/`Stop`) while freeing `max_parallel` capacity and returning the
          stranded `running` task to `planned`."""
        abandoned = self.st.all(
            "SELECT d.* FROM dispatches d JOIN tasks t ON d.task_id=t.task_id "
            "WHERE t.repo=? AND d.state IN ('pending','spawning','running','reported','expired','finalizing') "
            "AND d.grace_until < ? ORDER BY d.created ASC",
            self.repo, now,
        )
        reconciled: list[str] = []
        touched_tasks: set[str] = set()
        for d in abandoned:
            tid = d["task_id"]
            if d.get("worker_id"):
                t = self.st.task(tid)
                wt = Path(t["worktree"]) if t and t.get("worktree") else None
                has_newer = bool(self.st.all(
                    "SELECT dispatch_id FROM dispatches WHERE task_id=? AND dispatch_id!=? AND created>=?",
                    tid, d["dispatch_id"], d["created"],
                ))
                if t and t["state"] == "running" and not has_newer and wt and (wt / INBOX / "report.json").exists():
                    self.done(tid, dispatch_id=d["dispatch_id"], keep_expired_binding=True)
                    reconciled.append(d["dispatch_id"])
                    continue
                # Keep binding active as `expired` so H4 denies any late tool calls until stop!
                if d["state"] != "expired":
                    self.st.update_dispatch(d["dispatch_id"], state="expired")
                    reconciled.append(d["dispatch_id"])
                if t and t["state"] == "running" and not has_newer:
                    touched_tasks.add(tid)
            else:
                self.st.update_dispatch(d["dispatch_id"], state="done", ended=now)
                reconciled.append(d["dispatch_id"])
                touched_tasks.add(tid)
        for tid in touched_tasks:
            t = self.st.task(tid)
            if t and t["state"] == "running":
                still_active = self.st.dispatches(
                    "task_id=? AND state IN ('pending','spawning','running')",
                    tid,
                )
                if not still_active:
                    self.st.update_task(tid, state="planned",
                                        reason="dispatch abandoned past grace window", updated=now)
        return reconciled

    def _cancel_stalled_auto(self, goal_fp: str, target: str, target_params: str | None, now: float) -> list[str]:
        """Cancel existing auto-generated `planned` retries for a stalled target while leaving
        explicitly proposed (`priority=3`) tasks available."""
        rows = self.st.all(
            "SELECT task_id FROM tasks WHERE repo=? AND goal=? AND target=? AND "
            "COALESCE(target_params,'')=? AND state='planned' AND priority IN (1,4,5)",
            self.repo, goal_fp, target, target_params or "")
        out = []
        for r in rows:
            self.st.update_task(r["task_id"], state="cancelled",
                                reason="stalled (12h without improvement)", updated=now, settled=now)
            out.append(r["task_id"])
        return out

    def for_repo(self, repo: str) -> "Controller":
        """Return a controller bound to `repo` sharing this controller's home/clock/verifier."""
        if repo == self.repo:
            return self
        return Controller(
            home=self.home, repo=repo,
            clock=self.clock, verifier=self.verifier, remote_url=self.remote_url,
        )

    def _meta_key(self, name: str) -> str:
        """Namespace per-repository controller caches in the shared SQLite `meta` table."""
        return f"{name}:{self.repo}"

    def _enqueue_auto(self, goal_fp: str, priority: int, domain: str, target: str, title: str,
                      scope: str, target_params: str | None = None,
                      target_bound: int | str | None = None,
                      related: list[dict] | None = None) -> dict | None:
        """Create a planned task unless an equal-or-higher-priority planned/running task already
        exists for `(goal, target, target_params)` with a matching bound. If only a lower-priority
        `planned` task exists (e.g. P4 when a newly proved family triggers P2) or a same-priority
        `planned` task has a stale `target_bound`, upgrade/reconcile it in place if never
        committed/published; otherwise close its draft PR and issue a new task ID."""
        want_bound = str(target_bound) if target_bound is not None else None
        related = list(related or [])[:50]
        # Atomically check for existing task and insert/upgrade when no remote PR close is needed.
        with self.st.transaction():
            existing = self.st.all(
                "SELECT task_id, priority, state, pr, worktree, branch, target_bound FROM tasks "
                "WHERE repo=? AND goal=? AND target=? AND "
                "COALESCE(target_params,'')=? AND state IN ('planned','running')",
                self.repo, goal_fp, target, target_params or "")
            if existing:
                if any(
                    r["state"] == "running"
                    or int(r["priority"]) < priority
                    or (int(r["priority"]) == priority and r.get("target_bound") == want_bound)
                    for r in existing
                ):
                    return None
                up = existing[0]
                wt_exists = bool(up.get("worktree")) or self.path("worktrees", self.key, up["task_id"]).exists()
                if up["pr"] is None and not wt_exists:
                    tid = up["task_id"]
                    desc = {
                        "schema": "sigaba.task.v2",
                        "task_id": tid,
                        "goal": goal_fp,
                        "target": target,
                        "target_params": target_params,
                        "target_bound": target_bound,
                        "domain": domain,
                        "title": title[:200],
                        "scope": scope[:4000],
                        "related": related or [],
                    }
                    self.st.update_task(
                        tid, domain=domain, priority=priority,
                        target_bound=str(target_bound) if target_bound is not None else None,
                        descriptor=json.dumps(desc), updated=self.clock(),
                    )
                    return desc
                # Reserve `up` as `upgrading` under lock so `next()` cannot dispatch it while we close its PR.
                self.st.update_task(up["task_id"], state="upgrading", updated=self.clock())
                need_close = up
            else:
                need_close = None
                tid = R.new_uuid()
                desc = {
                    "schema": "sigaba.task.v2",
                    "task_id": tid,
                    "goal": goal_fp,
                    "target": target,
                    "target_params": target_params,
                    "target_bound": target_bound,
                    "domain": domain,
                    "title": title[:200],
                    "scope": scope[:4000],
                    "related": related or [],
                }
                now = self.clock()
                self.st.x(
                    "INSERT INTO tasks(task_id,repo,goal,domain,priority,target,target_params,target_bound,"
                    "descriptor,branch,state,created,updated) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)",
                    tid, self.repo, goal_fp, domain, priority, target, target_params,
                    str(target_bound) if target_bound is not None else None,
                    json.dumps(desc), f"research/{tid}", "planned", now, now)
                return desc
        # Already committed or published -> close draft PR outside DB lock, then cancel & insert atomically.
        up = need_close
        try:
            pr_num = up["pr"]
            if pr_num is None and up.get("branch"):
                existing_pr = self.gh.find_pr(up["branch"])
                if existing_pr and existing_pr.get("state") == "OPEN":
                    pr_num = existing_pr["number"]
            if pr_num is not None:
                pr_obj = self.gh.view_pr(pr_num)
                if pr_obj.get("state") == "OPEN" and pr_obj.get("isDraft"):
                    self.gh.close(pr_num, f"Superseded by higher-priority P{priority} task.")
        except Exception:
            with self.st.transaction():
                self.st.update_task(up["task_id"], state="planned", updated=self.clock())
            raise
        with self.st.transaction():
            # Recheck under lock in case another controller already replaced/inserted this target.
            recheck = self.st.all(
                "SELECT task_id, priority, state, target_bound FROM tasks "
                "WHERE repo=? AND goal=? AND target=? AND "
                "COALESCE(target_params,'')=? AND state IN ('planned','running') AND task_id!=?",
                self.repo, goal_fp, target, target_params or "", up["task_id"],
            )
            if any(
                r["state"] == "running"
                or int(r["priority"]) < priority
                or (int(r["priority"]) == priority and r.get("target_bound") == want_bound)
                for r in recheck
            ):
                return None
            self.st.update_task(up["task_id"], state="cancelled",
                                reason=f"superseded by higher-priority P{priority} task",
                                updated=self.clock(), settled=self.clock())
            related = list(related or [])[:49] + [
                {"task": up["task_id"], "relation": "successor_of", "reason": f"upgraded to P{priority}"}
            ]
            tid = R.new_uuid()
            desc = {
                "schema": "sigaba.task.v2",
                "task_id": tid,
                "goal": goal_fp,
                "target": target,
                "target_params": target_params,
                "target_bound": target_bound,
                "domain": domain,
                "title": title[:200],
                "scope": scope[:4000],
                "related": related or [],
            }
            now = self.clock()
            self.st.x(
                "INSERT INTO tasks(task_id,repo,goal,domain,priority,target,target_params,target_bound,"
                "descriptor,branch,state,created,updated) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)",
                tid, self.repo, goal_fp, domain, priority, target, target_params,
                str(target_bound) if target_bound is not None else None,
                json.dumps(desc), f"research/{tid}", "planned", now, now)
            return desc

    def _cancel_planned_priority(self, goal_fp: str, target: str, priority: int, reason: str,
                                 now: float, pr_by_num: dict[int, dict],
                                 target_params: str | None = None,
                                 match_params: bool = False) -> list[str]:
        """Cancel obsolete local `planned` tasks of a given priority for `(goal_fp, target)`,
        closing any OPEN draft PR first."""
        out: list[str] = []
        if match_params:
            rows = self.st.tasks(
                "repo=? AND goal=? AND target=? AND COALESCE(target_params,'')=? AND priority=? AND state='planned'",
                self.repo, goal_fp, target, target_params or "", priority,
            )
        else:
            rows = self.st.tasks(
                "repo=? AND goal=? AND target=? AND priority=? AND state='planned'",
                self.repo, goal_fp, target, priority,
            )
        for t in rows:
            pr_num = t["pr"]
            if pr_num is None and t.get("branch"):
                existing_pr = self.gh.find_pr(t["branch"])
                if existing_pr and existing_pr.get("state") == "OPEN" and existing_pr.get("isDraft"):
                    pr_num = existing_pr["number"]
            if pr_num is not None:
                pr_obj = pr_by_num.get(pr_num) or self.gh.view_pr(pr_num)
                if pr_obj.get("state") == "OPEN" and pr_obj.get("isDraft"):
                    self.gh.close(pr_num, f"Superseded: {reason}.")
            self.st.update_task(t["task_id"], state="cancelled", reason=reason, updated=now, settled=now)
            out.append(t["task_id"])
        return out

    def sync(self) -> dict:
        now = self.clock()
        self._reconcile_abandoned_dispatches(now)
        self.update_base(fetch=True)
        self.update_records()
        dag, env, st, h_eff = self._env_and_status()
        open_raw = self.gh.list_prs(state="open", limit=None)
        closed_raw = self.gh.list_prs(state="closed", limit=None)
        all_prs = list({p["number"]: p for p in (*closed_raw, *open_raw)}.values())
        pr_by_num = {p["number"]: p for p in all_prs}
        open_task_prs, closed_task_prs = self._parse_task_prs(all_prs, now)
        shared_attempts = self._collect_shared_attempts(open_task_prs, closed_task_prs, dag)
        attempt_earliest: dict[tuple[str, str, str | None], float] = {}
        for op in (*open_task_prs, *closed_task_prs):
            od = op["descriptor"]
            tk = (od["goal"], od["target"], od.get("target_params"))
            for r in op.get("reports", []):
                rts = r.get("ts")
                if rts is not None and rts <= now:
                    prev = attempt_earliest.get(tk)
                    if prev is None or rts < prev:
                        attempt_earliest[tk] = rts
        timers = self.st.get(self._meta_key("stall_timers"), {})

        # 1. Reconcile local tasks with merged/closed/gate-rejected PRs on GitHub, and promote
        # `waiting_goal` completed drafts to `ready` once their goal lands on `main`.
        main_goal_fps = {g["fingerprint"] for g in self._main_goals()}
        settled_count = 0
        requeued_gate: list[str] = []
        for t in self.st.tasks("repo=? AND state IN ('planned','running','ready','blocked','waiting_goal')", self.repo):
            if t["state"] == "waiting_goal" and t["goal"] in main_goal_fps:
                if t["pr"]:
                    p_wg = pr_by_num.get(t["pr"])
                    if p_wg is None:
                        try:
                            p_wg = self.gh.view_pr(t["pr"])
                        except (RemoteError, KeyError):
                            p_wg = None
                    if p_wg and p_wg.get("state") == "OPEN" and p_wg.get("isDraft"):
                        self.gh.ready(t["pr"])
                    for op in open_task_prs:
                        if op["pr"] == t["pr"]:
                            op["is_draft"] = False
                            op["stale"] = False
                self.st.update_task(t["task_id"], state="ready", reason=None, updated=now)
                t["state"] = "ready"
            if not t["pr"]:
                continue
            p = pr_by_num.get(t["pr"])
            if p is None:
                try:
                    p = self.gh.view_pr(t["pr"])
                except (RemoteError, KeyError):
                    continue
            if p["state"] in ("MERGED", "CLOSED"):
                new_st = "merged" if p["state"] == "MERGED" else "closed"
                self.st.update_task(t["task_id"], state=new_st, updated=now, settled=now)
                for d in self.st.dispatches(
                    "task_id=? AND state IN ('pending','spawning','running','reported','expired')",
                    t["task_id"],
                ):
                    if d.get("worker_id"):
                        # Keep expired binding until Stop so H4 continues to deny tool calls,
                        # while setting grace_until=now frees capacity immediately.
                        self.st.update_dispatch(d["dispatch_id"], state="expired",
                                                deadline=now, grace_until=now)
                    else:
                        self.st.update_dispatch(d["dispatch_id"], state="done", ended=now)
                settled_count += 1
            elif p["state"] == "OPEN" and t["state"] == "ready" and not p.get("isDraft"):
                gate_reason = self._fresh_gate_rejection(t["pr"], p)
                if gate_reason == "gate: author not-accepted":
                    self.st.update_task(t["task_id"], state="blocked",
                                        reason=gate_reason, updated=now)
                elif gate_reason is not None:
                    retries = int(t.get("gate_retries") or 0) + 1
                    if retries <= MAX_GATE_RETRIES:
                        self.gh.to_draft(t["pr"])
                        for op in open_task_prs:
                            if op["pr"] == t["pr"]:
                                op["is_draft"] = True
                        self.st.update_task(t["task_id"], state="planned", gate_retries=retries,
                                            reason=f"gate retry {retries}/{MAX_GATE_RETRIES}: {gate_reason}",
                                            updated=now)
                        requeued_gate.append(t["task_id"])
                    else:
                        self.st.update_task(t["task_id"], state="blocked", gate_retries=retries,
                                            reason=f"gate rejected {retries} times: {gate_reason}",
                                            updated=now)

        # Active claims on GitHub (non-stale open PRs) keyed by `(goal, target, target_params)`.
        claimed_targets: dict[tuple[str, str, str | None], dict] = {}
        stale_prs_by_target: dict[tuple[str, str, str | None], dict] = {}
        for op in open_task_prs:
            d = op["descriptor"]
            tk = (d["goal"], d["target"], d.get("target_params"))
            if not op["stale"]:
                claimed_targets[tk] = op
            else:
                stale_prs_by_target[tk] = op

        # 2. Per-goal cone, invalidation cascade, and P1-P5 auto-generation.
        goals = self._main_goals()
        created: list[dict] = []
        cancelled: list[str] = []
        expired_dispatches: list[str] = []
        stalled_targets: list[str] = []
        goal_snapshots: dict[str, dict] = {}

        for g in goals:
            fp = g["fingerprint"]
            goal_obj = g["goal"]
            task_descs = [op["descriptor"] for op in (*open_task_prs, *closed_task_prs)] + [
                lt["descriptor"] for lt in self.st.tasks("repo=? AND goal=?", self.repo, fp)
            ]
            backup_props = D.scope_backup_props(dag, fp, task_descs)
            for op in (*open_task_prs, *closed_task_prs):
                od = op["descriptor"]
                if od.get("goal") == fp and re.search(r"\bbackup\b", f"{od.get('title', '')} {od.get('scope', '')}", flags=re.I):
                    for r in op.get("reports", []):
                        for e in (r.get("report") or {}).get("established") or []:
                            if isinstance(e, str) and e.startswith("prop:"):
                                backup_props.add(e.removeprefix("prop:"))
                            elif isinstance(e, dict):
                                for ref in (e.get("refs") or []):
                                    if isinstance(ref, str) and ref.startswith("prop:"):
                                        backup_props.add(ref.removeprefix("prop:"))
            cone = D.goal_cone(dag, st, goal_obj, h_eff, backup_props=backup_props)
            invalidated_set = set(cone["invalidated_roots"])
            dominated_set = set(cone["dominated_roots"])
            active_props = set(cone["props"])

            # Superseded P3 leaf cascade: if a prop target is already Proved/Disproved on `main`,
            # cancel local planned/running/blocked tasks, expire dispatches, and close OPEN draft PRs.
            for t in self.st.tasks("repo=? AND goal=? AND state IN ('planned','running','blocked')", self.repo, fp):
                tgt = t["target"]
                if not tgt.startswith("prop:"):
                    continue
                pname = tgt.removeprefix("prop:")
                pstatus = st.props.get(pname, {}).get("status")
                if pstatus in ("Proved", "Disproved"):
                    for d in self.st.dispatches("task_id=? AND state IN ('pending','spawning','running')",
                                                t["task_id"]):
                        self.st.update_dispatch(d["dispatch_id"], state="expired",
                                                deadline=now, grace_until=now + DEFAULT_GRACE_SECONDS)
                        expired_dispatches.append(d["dispatch_id"])
                    pr_num = t["pr"]
                    if pr_num is None and t.get("branch"):
                        existing_pr = self.gh.find_pr(t["branch"])
                        if existing_pr and existing_pr.get("state") == "OPEN" and existing_pr.get("isDraft"):
                            pr_num = existing_pr["number"]
                    if pr_num is not None:
                        pr_obj = pr_by_num.get(pr_num) or self.gh.view_pr(pr_num)
                        if pr_obj.get("state") == "OPEN" and pr_obj.get("isDraft"):
                            self.gh.close(pr_num, f"Superseded: `{tgt}` is now {pstatus} on `main`.")
                    self.st.update_task(t["task_id"], state="cancelled",
                                        reason=f"superseded: {tgt} already {pstatus}", updated=now, settled=now)
                    cancelled.append(t["task_id"])

            # Invalidation & dominated cascade: cancel obsolete local planned tasks & expire running dispatches.
            if invalidated_set or dominated_set:
                inv_props = D.reachable_props(st, list(invalidated_set | dominated_set)) - active_props
                for t in self.st.tasks("repo=? AND goal=? AND state IN ('planned','running')", self.repo, fp):
                    tgt = t["target"]
                    if tgt.startswith("prop:") and tgt.removeprefix("prop:") in inv_props:
                        if t["state"] == "planned":
                            self.st.update_task(t["task_id"], state="cancelled",
                                                reason="invalidated or dominated", updated=now, settled=now)
                            cancelled.append(t["task_id"])
                        elif t["state"] == "running":
                            for d in self.st.dispatches("task_id=? AND state IN ('pending','spawning','running')",
                                                        t["task_id"]):
                                self.st.update_dispatch(d["dispatch_id"], state="expired",
                                                        deadline=now, grace_until=now + DEFAULT_GRACE_SECONDS)
                                expired_dispatches.append(d["dispatch_id"])
                            self.st.update_task(t["task_id"], state="cancelled",
                                                reason="invalidated in flight", updated=now, settled=now)
                            cancelled.append(t["task_id"])

            # Save goal snapshot for prefix-cached worker prompts (including ready-PR pending results).
            peer_scopes = [
                {"pr": op["pr"], "domain": op["descriptor"]["domain"],
                 "target": op["descriptor"]["target"], "scope": op["descriptor"]["scope"]}
                for op in open_task_prs if op["descriptor"]["goal"] == fp and not op["stale"]
            ]
            pending_ready = [
                {
                    "pr": op["pr"], "url": op["url"], "domain": op["descriptor"]["domain"],
                    "target": op["descriptor"]["target"], "target_params": op["descriptor"].get("target_params"),
                    "title": op["descriptor"].get("title", ""),
                    "summary": (op["reports"][-1]["report"].get("summary", "") if op.get("reports") else ""),
                }
                for op in open_task_prs
                if op["descriptor"]["goal"] == fp and not op["is_draft"]
            ]
            goal_snapshots[fp] = {
                "goal": fp,
                "cone": cone,
                "h_eff": {f"{a}:{p}": v for (a, p), v in sorted(h_eff.items())},
                "peer_open_scopes": peer_scopes,
                "pending_ready_prs": pending_ready,
                "synced_at": now,
            }

            # Check goal threshold stopping condition (and cancel obsolete queued tasks if achieved).
            thresh = goal_obj["objective"].get("threshold")
            kind = goal_obj["kind"]
            assump_achieved = False
            if kind == "assumption":
                eff_thresh = thresh if thresh is not None else 0
                p_param = goal_obj.get("params")
                a_ids = set(cone.get("assumption_ids") or [])
                if a_ids:
                    min_eff = min(
                        (v["bits"] for (a_id, p_id), v in h_eff.items()
                         if a_id in a_ids and (p_param is None or p_id == p_param)),
                        default=None,
                    )
                    assump_achieved = min_eff is not None and min_eff <= eff_thresh
            goal_achieved = (
                (kind == "primitive" and thresh is not None and cone["best_cost"] is not None and cone["best_cost"] <= thresh)
                or assump_achieved
                or (kind == "statement" and bool(goal_obj.get("roots")) and all(
                    st.props.get(r.removeprefix("prop:"), {}).get("status") in ("Proved", "Disproved")
                    for r in goal_obj.get("roots", [])))
            )
            if goal_achieved:
                for t in self.st.tasks("repo=? AND goal=? AND state='planned'", self.repo, fp):
                    self.st.update_task(t["task_id"], state="cancelled",
                                        reason="goal stopping condition reached", updated=now, settled=now)
                    cancelled.append(t["task_id"])
                continue

            # Cancel local preplanned P2/P3 tasks whose `(goal, target, target_params)` is now
            # claimed by an active peer PR.
            for t in self.st.tasks("repo=? AND goal=? AND state='planned' AND priority IN (2,3)", self.repo, fp):
                claim = claimed_targets.get((fp, t["target"], t.get("target_params")))
                if claim and claim["task_id"] != t["task_id"]:
                    self.st.update_task(t["task_id"], state="cancelled",
                                        reason=f"claimed by active peer PR #{claim['pr']}", updated=now, settled=now)
                    cancelled.append(t["task_id"])

            # Resolve order-independent anchor for primitive / assumption goals from declaration metadata.
            goal_anchors = D.resolve_goal_anchors(dag, goal_obj, st=st)
            anchor = goal_anchors[0] if goal_anchors else (
                sorted(goal_obj["definitions"])[0] if goal_obj.get("definitions") else ""
            )

            # Compute latest breaking-attack timestamp for any invalidated submissions in this goal
            # so both P1 and P5 redesign timers reset on invalidation (§4.3).
            inv_ts: float | None = None
            if cone["invalidated_roots"]:
                inv_set = set(cone["invalidated_roots"])
                break_times: list[float] = []
                for s in D.submission_states(st, h_eff):
                    if s["prop"] not in inv_set:
                        continue
                    for prem in s.get("premises") or []:
                        eff = h_eff.get((prem.get("assumption_id"), prem.get("p_id")))
                        if eff:
                            for bp in eff.get("by") or []:
                                if (bt := parse_iso(st.proved_times.get(bp))) is not None:
                                    break_times.append(bt)
                inv_ts = max(break_times) if break_times else None

            # P1: Redesign / initial construction for primitive goals when N*(G) is ∞ (and no active
            # open root) OR when an invalidated proved submission caused N*(G) to increase (§4.3).
            if kind == "primitive":
                subs_now = D.submission_states(st, h_eff)
                has_active_open = any(st.props.get(r, {}).get("status") == "Open" for r in cone["active_roots"])
                inv_cheaper = sorted(
                    s["prop"] for s in subs_now
                    if s["prop"] in cone["invalidated_roots"] and s["status"] == "Proved"
                    and (cone["best_cost"] is None or (s["N"] is not None and s["N"] < cone["best_cost"]))
                )
                need_p1 = (cone["best_cost"] is None and not has_active_open) or bool(inv_cheaper)
                if need_p1:
                    rec_key = f"{fp}:{anchor}:p1"
                    rec_val = f"{cone['best_cost'] if cone['best_cost'] is not None else 'inf'}:{','.join(cone['invalidated_roots'])}"
                    p1_since = inv_ts if cone["invalidated_roots"] else attempt_earliest.get((fp, anchor, None))
                    if not self._update_stall_timer(timers, rec_key, rec_val, now, shared_since=p1_since):
                        rel = [
                            {"prop": f"prop:{p}", "relation": "redesigns_after"}
                            for p in (inv_cheaper or cone["invalidated_roots"])[:50]
                        ]
                        if cone["invalidated_roots"]:
                            bound_note = (
                                f" with certified cost N < {cone['best_cost']}"
                                if cone["best_cost"] is not None else ""
                            )
                            scope = (f"Previous submission(s) {', '.join(cone['invalidated_roots'])} "
                                     "were invalidated by proven attacks. Construct a new valid "
                                     f"Submission P R under current H_eff{bound_note} (re-parameterize, "
                                     "switch assumption in R, or propose a child goal with extended R').")
                            title = f"Redesign valid submission for {anchor}"
                        else:
                            scope = f"Construct an initial valid Submission P R for {anchor} under current H_eff."
                            title = f"Construct initial submission for {anchor}"
                        if d := self._enqueue_auto(
                            fp, 1, "design", anchor, title, scope,
                            target_bound=cone["best_cost"], related=rel,
                        ):
                            created.append(d)
                    else:
                        stalled_targets.append(rec_key)
                        cancelled.extend(self._cancel_stalled_auto(fp, anchor, None, now))
                else:
                    cancelled.extend(self._cancel_planned_priority(
                        fp, anchor, 1, "P1 trigger no longer active", now, pr_by_num,
                    ))

            # Map each canonical `assumption_id` to its exact declaring `definition:<Name>`.
            def_by_path = {n.path: n.name for n in dag.by_kind("definition")}
            aid_to_def: dict[str, str] = {}
            for def_path, aids in st.declared_assumptions.items():
                if (dname := def_by_path.get(def_path)):
                    for aid in aids:
                        aid_to_def.setdefault(aid, f"definition:{dname}")

            # P2: Instantiate proved attack_family claims against active premises.
            proved_families = [c for c in st.claims if c.get("claim_kind") == "attack_family"
                               and st.props.get(c["prop"], {}).get("status") == "Proved"]
            def_node_by_path = {n.path: n for n in dag.by_kind("definition")}
            merged_p2_done: set[tuple[str, str, str]] = set()
            for cp in closed_task_prs:
                if cp.get("state") != "MERGED":
                    continue
                cd = cp["descriptor"]
                if cd.get("goal") != fp or not cd.get("target_params"):
                    continue
                for r_item in cd.get("related") or []:
                    if r_item.get("relation") == "instantiates_attack" and r_item.get("prop"):
                        merged_p2_done.add((
                            r_item["prop"].removeprefix("prop:"),
                            cd["target"],
                            cd["target_params"],
                        ))
            for fam in proved_families:
                fam_prop = fam["prop"]
                for prem in cone["active_premises"]:
                    if prem.get("assumption_id") != fam.get("assumption_id"):
                        continue
                    a_id = prem.get("assumption_id")
                    p_id = prem.get("p_id")
                    adef = aid_to_def.get(a_id)
                    if not adef:
                        continue
                    # Skip only if THIS specific family has already been instantiated at `(a_id, p_id)`
                    # (either by a proved attack whose proof uses this family or a merged P2 task for it).
                    if (fam_prop, adef, p_id) in merged_p2_done:
                        continue
                    fam_checked = False
                    for c in st.claims:
                        if (c.get("claim_kind") != "attack"
                                or c.get("assumption_id") != a_id
                                or c.get("p_id") != p_id
                                or st.props.get(c["prop"], {}).get("status") != "Proved"):
                            continue
                        c_info = st.props.get(c["prop"], {})
                        for spath in c_info.get("solutions") or []:
                            sol = st.solutions.get(spath)
                            uses = (sol.get("uses") or []) if sol else []
                            if (sol and sol.get("proof_type") != "disprove"
                                    and fam_prop in uses
                                    and all(st.props.get(u, {}).get("status") == "Proved" for u in uses)):
                                fam_checked = True
                                break
                        if fam_checked:
                            break
                    if fam_checked:
                        continue
                    tgt = adef
                    claim = claimed_targets.get((fp, tgt, p_id))
                    if claim:
                        local_t = self.st.task(claim["task_id"])
                        if not (local_t and local_t["state"] == "planned" and int(local_t["priority"]) > 2):
                            continue
                    related_p2 = [{"prop": f"prop:{fam_prop}", "relation": "instantiates_attack"}]
                    if (fp, tgt, p_id) in stale_prs_by_target:
                        related_p2.append({"task": stale_prs_by_target[(fp, tgt, p_id)]["task_id"],
                                           "relation": "successor_of", "reason": "stale draft lease expired"})
                    if d := self._enqueue_auto(
                        fp, 2, "cryptanalysis", tgt,
                        f"Instantiate {fam_prop} at active premise",
                        f"Instantiate proved attack family `{fam_prop}` at parameter `{p_id}` "
                        f"on `{adef}` used by `{prem['submission']}` (needs {prem.get('k')} bits) to prove a concrete Attack.",
                        target_params=p_id,
                        related=related_p2,
                    ):
                        created.append(d)

            # P3: Close open leaves (deduplicated against non-stale open PRs on GitHub).
            backup_root_by_leaf: dict[str, str] = {}
            for bp in sorted(backup_props):
                for rp in D.reachable_props(st, [bp]):
                    backup_root_by_leaf.setdefault(rp, bp)
            for leaf in cone["leaves"]:
                tgt = f"prop:{leaf}"
                if (fp, tgt, None) in claimed_targets:
                    continue
                related = []
                if (fp, tgt, None) in stale_prs_by_target:
                    related.append({"task": stale_prs_by_target[(fp, tgt, None)]["task_id"],
                                    "relation": "successor_of", "reason": "stale draft lease expired"})
                dom = "cryptanalysis" if kind == "assumption" else "design"
                bak_root = backup_root_by_leaf.get(leaf)
                scope = (
                    f"Prove `prop:{leaf}`, reduce it via a sketch, or refute it "
                    f"(backup leaf for `prop:{bak_root}`)."
                    if bak_root else f"Prove `prop:{leaf}`, reduce it via a sketch, or refute it."
                )
                if d := self._enqueue_auto(
                    fp, 3, dom, tgt, f"Close open leaf {leaf}",
                    scope,
                    related=related,
                ):
                    created.append(d)

            # P4: Attack active premises & minimize attack cost (< H_eff).
            def _has_improving_open_attack(a_ids_chk: set[str], p_chk: str | None, bound_bits: int | None) -> bool:
                for c in st.claims:
                    p = c.get("prop")
                    if st.props.get(p, {}).get("status") != "Open":
                        continue
                    if kind == "assumption" and p not in cone["active_roots"]:
                        continue
                    if c.get("assumption_id") not in a_ids_chk:
                        continue
                    eff_bound = bound_bits
                    if eff_bound is None and c.get("H0") is not None:
                        eff_bound = int(c["H0"])
                    ck = c.get("claim_kind")
                    if ck == "attack":
                        if p_chk is None or c.get("p_id") == p_chk:
                            if eff_bound is None or (c.get("c") is not None and int(c["c"]) < eff_bound):
                                return True
                    elif ck == "refute_premise":
                        if p_chk is None or c.get("p_id") == p_chk:
                            if eff_bound is None or (c.get("k") is not None and int(c["k"]) <= eff_bound):
                                return True
                return False

            p4_targets: list[tuple[str, str | None, int | None, str, str, float | None]] = []
            if kind == "assumption":
                p_param = goal_obj.get("params")
                a_ids = set(cone.get("assumption_ids") or [])
                eff_bits = None
                by_props: list[str] = []
                if a_ids:
                    for (a_id, p_id), v in h_eff.items():
                        if a_id not in a_ids:
                            continue
                        if p_param is None or p_id == p_param:
                            if eff_bits is None or v["bits"] < eff_bits:
                                eff_bits = v["bits"]
                                by_props = list(v["by"])
                shared_ts = max((t for p in by_props if (t := parse_iso(st.proved_times.get(p))) is not None), default=None)
                if eff_bits is None or (eff_bits > (thresh or 0)):
                    if a_ids and _has_improving_open_attack(a_ids, p_param, eff_bits):
                        cancelled.extend(self._cancel_planned_priority(
                            fp, anchor, 4, "active open attack already aims below H_eff",
                            now, pr_by_num, target_params=p_param, match_params=True,
                        ))
                    else:
                        p4_targets.append((
                            anchor, p_param, eff_bits,
                            f"Find an explicit Attack on {anchor} with c < {eff_bits if eff_bits is not None else 'H₀'}.",
                            f"{fp}:{anchor}:{p_param or ''}:p4", shared_ts,
                        ))
            elif kind == "primitive":
                # Key P4 on exact active premises `(a_id, p_id)` when available so any drop in
                # `H_eff(a_id, p_id)` resets its 12-hour stall timer.
                seen_prem: set[tuple[str, str]] = set()
                live_p4_params: set[tuple[str, str]] = set()
                for prem in cone["active_premises"]:
                    a_id, p_id = prem.get("assumption_id"), prem.get("p_id")
                    if not a_id or not p_id or (a_id, p_id) in seen_prem:
                        continue
                    seen_prem.add((a_id, p_id))
                    adef = aid_to_def.get(a_id)
                    if not adef:
                        continue
                    live_p4_params.add((adef, p_id))
                    eff = h_eff.get((a_id, p_id))
                    abits = eff["bits"] if eff is not None else None
                    by_props = eff["by"] if eff is not None else []
                    shared_ts = max((t for p in by_props if (t := parse_iso(st.proved_times.get(p))) is not None), default=None)
                    if _has_improving_open_attack({a_id}, p_id, abits):
                        cancelled.extend(self._cancel_planned_priority(
                            fp, adef, 4, "active open attack already aims below H_eff",
                            now, pr_by_num, target_params=p_id, match_params=True,
                        ))
                        continue
                    p4_targets.append((
                        adef, p_id, abits,
                        f"Attack active premise {adef} ({a_id[:12]}, {p_id[:12]}) requiring {prem.get('k')} bits "
                        f"(current H_eff={abits if abits is not None else 'H₀'}).",
                        f"{fp}:{a_id}:{p_id}:p4", shared_ts,
                    ))
                # Cancel/expire obsolete parameter-specific P2 and P4 tasks whose premise is no longer
                # active in Cone(G) (preserving premises still shared by any live submission).
                for t in self.st.tasks(
                    "repo=? AND goal=? AND priority IN (2, 4) AND target_params IS NOT NULL AND state IN ('planned','running')",
                    self.repo, fp,
                ):
                    if (t["target"], t["target_params"]) not in live_p4_params:
                        if t["state"] == "running":
                            for d in self.st.dispatches("task_id=? AND state IN ('pending','spawning','running')",
                                                        t["task_id"]):
                                self.st.update_dispatch(d["dispatch_id"], state="expired",
                                                        deadline=now, grace_until=now + DEFAULT_GRACE_SECONDS)
                                expired_dispatches.append(d["dispatch_id"])
                        pr_num = t["pr"]
                        if pr_num is None and t.get("branch"):
                            existing_pr = self.gh.find_pr(t["branch"])
                            if existing_pr and existing_pr.get("state") == "OPEN" and existing_pr.get("isDraft"):
                                pr_num = existing_pr["number"]
                        if pr_num is not None:
                            pr_obj = pr_by_num.get(pr_num) or self.gh.view_pr(pr_num)
                            if pr_obj.get("state") == "OPEN" and pr_obj.get("isDraft"):
                                self.gh.close(pr_num, "Superseded: premise is no longer active in Cone(G).")
                        self.st.update_task(t["task_id"], state="cancelled",
                                            reason="obsolete premise: no longer active in Cone(G)",
                                            updated=now, settled=now)
                        cancelled.append(t["task_id"])
                if not p4_targets and not live_p4_params:
                    for adef in cone["assumptions"]:
                        p4_targets.append((
                            adef, None, None,
                            f"Attack assumption {adef} used in Cone(G) to lower H_eff and test active premises.",
                            f"{fp}:{adef}:p4", None,
                        ))
            for atgt, aparams, abits, ascope, rec_key, shared_ts in p4_targets:
                rec_val = str(abits)
                eff_since = shared_ts if shared_ts is not None else attempt_earliest.get((fp, atgt, aparams))
                if not self._update_stall_timer(timers, rec_key, rec_val, now, shared_since=eff_since):
                    if d := self._enqueue_auto(
                        fp, 4, "cryptanalysis", atgt,
                        f"Lower attack cost on {atgt}", ascope,
                        target_params=aparams, target_bound=abits,
                    ):
                        created.append(d)
                else:
                    stalled_targets.append(rec_key)
                    cancelled.extend(self._cancel_stalled_auto(fp, atgt, aparams, now))

            # P5: Minimize design cost (< N*(G)) for primitive goals.
            if kind == "primitive" and cone["best_cost"] is not None:
                best_n = cone["best_cost"]
                best_p = (cone.get("best_submission") or {}).get("prop")
                best_ts = parse_iso(st.proved_times.get(best_p)) if best_p else None
                if cone["invalidated_roots"]:
                    if inv_ts is not None:
                        shared_ts = max(t for t in (best_ts, inv_ts) if t is not None)
                    else:
                        shared_ts = None
                else:
                    shared_ts = best_ts if best_ts is not None else attempt_earliest.get((fp, anchor, None))
                has_cheaper_open = any(
                    s["status"] == "Open" and s["valid_now"] and s["N"] is not None and s["N"] < best_n
                    for s in D.submission_states(st, h_eff) if s["prop"] in cone["active_roots"]
                )
                if not has_cheaper_open:
                    rec_key = f"{fp}:{anchor}:p5"
                    rec_val = f"{best_n}:{','.join(cone['invalidated_roots'])}"
                    if not self._update_stall_timer(timers, rec_key, rec_val, now, shared_since=shared_ts):
                        if d := self._enqueue_auto(
                            fp, 5, "design", anchor,
                            f"Reduce cost below {best_n} for {anchor}",
                            f"Construct a new valid Submission P R for {anchor} under current H_eff "
                            f"with certified cost N < {best_n} (complete proof or sketch).",
                            target_bound=best_n,
                        ):
                            created.append(d)
                    else:
                        stalled_targets.append(rec_key)
                        cancelled.extend(self._cancel_stalled_auto(fp, anchor, None, now))
                else:
                    cancelled.extend(self._cancel_planned_priority(
                        fp, anchor, 5, "cheaper open submission already active", now, pr_by_num,
                    ))

        self.st.put(self._meta_key("stall_timers"), timers)
        self.st.put(self._meta_key("goal_snapshots"), goal_snapshots)
        self.st.put(self._meta_key("shared_attempts"),
                    {f"{k[0]}|{k[1]}|{k[2] or ''}": v for k, v in shared_attempts.items()})
        return {
            "env": env["id"],
            "goals": len(goals),
            "settled": settled_count,
            "requeued_gate": requeued_gate,
            "created": [d["task_id"] for d in created],
            "cancelled": cancelled,
            "expired_dispatches": expired_dispatches,
            "stalled": stalled_targets,
            "open_task_prs": len(open_task_prs),
            "effective_strengths": len(h_eff),
        }

    # -- propose ---------------------------------------------------------------------------------
    def propose(self, proposals: list[dict]) -> dict:
        if not isinstance(proposals, list) or not proposals:
            raise ProtocolError("proposals must be a non-empty JSON list")
        if len(proposals) > MAX_PROPOSALS:
            raise ProtocolError(f"at most {MAX_PROPOSALS} proposals per call")
        if not (self.base / ".git").exists():
            self.update_base()
            self.update_records()
        dag, _, st, h_eff = self._env_and_status()
        pending_by_fp = {g["fingerprint"]: g for g in self._pending_goals()}
        timers = self.st.get(self._meta_key("stall_timers"), {})
        now = self.clock()
        accepted: list[dict] = []
        seen_batch: set[tuple[str, str, str]] = set()
        with self.st.transaction():
            for p in proposals:
                gfp = p.get("goal")
                if not gfp:
                    raise ProtocolError("proposal missing `goal`")
                ginfo = self.goal(gfp)
                pinfo = None if ginfo else pending_by_fp.get(gfp)
                goal_obj = ginfo["goal"] if ginfo else (pinfo["goal"] if pinfo else None)
                if goal_obj is None:
                    raise ProtocolError(f"goal `{gfp}` is neither on main nor in an open PR")
                target = p.get("target")
                domain = p.get("domain")
                if domain not in ("design", "cryptanalysis"):
                    raise ProtocolError(f"invalid domain `{domain}`")
                # Validate target against Cone(G) (for pending goals, allow anchored definitions
                # newly introduced in that PR, but never arbitrary unrelated declarations).
                backup_props = D.scope_backup_props(dag, gfp, [p])
                cone = D.goal_cone(dag, st, goal_obj, h_eff, backup_props=backup_props)
                valid_targets = set(cone["anchors"]) | {f"prop:{x}" for x in cone["props"]} | set(cone["assumptions"])
                pending_added = set(pinfo.get("added_targets") or ()) if pinfo is not None else set()
                if pinfo is not None and goal_obj.get("kind") in ("primitive", "assumption"):
                    for dref in goal_obj.get("definitions") or []:
                        if dref in pending_added:
                            valid_targets.add(dref)
                if target not in valid_targets:
                    raise ProtocolError(f"target `{target}` is not in Cone(G)")
                # Verify `prop:` target actually exists on main or in the pending goal PR.
                if target.startswith("prop:"):
                    pname = target.removeprefix("prop:")
                    if pname not in st.props and target not in pending_added:
                        raise ProtocolError(f"target `{target}` does not exist on main or in pending goal PR")
                    # Reject concrete attack targets whose cost fails strict improvement (`c >= H_eff` / `H0`).
                    for cl in st.claims:
                        if cl.get("claim_kind") == "attack" and cl.get("prop") == pname:
                            eff = h_eff.get((cl.get("assumption_id"), cl.get("p_id")))
                            bound_bits = eff["bits"] if eff is not None else None
                            if cl.get("H0") is not None:
                                h0_b = int(cl["H0"])
                                bound_bits = h0_b if bound_bits is None else min(bound_bits, h0_b)
                            if bound_bits is not None and cl.get("c") is not None and int(cl["c"]) >= bound_bits:
                                raise ProtocolError(
                                    f"concrete attack `{target}` has c={cl['c']} >= H_eff={bound_bits}"
                                )
                # Validate `target_params` against goal params, active premises, or known assumption points.
                tp_val = p.get("target_params")
                if tp_val:
                    allowed_params: set[str] = {
                        str(prem["p_id"]) for prem in cone.get("active_premises") or []
                        if prem.get("p_id")
                    }
                    g_params = goal_obj.get("params")
                    if isinstance(g_params, str) and g_params:
                        allowed_params.add(g_params)
                    elif isinstance(g_params, list):
                        allowed_params.update(str(x) for x in g_params if x)
                    goal_aids = set(cone.get("assumption_ids") or ())
                    if target.startswith("definition:"):
                        t_path = f"dag/Definitions/Def_{target.removeprefix('definition:')}.lean"
                        goal_aids |= set(st.declared_assumptions.get(t_path) or ())
                    if goal_aids:
                        for cl in st.claims:
                            if cl.get("p_id") and cl.get("assumption_id") in goal_aids:
                                allowed_params.add(str(cl["p_id"]))
                    if str(tp_val) not in allowed_params:
                        raise ProtocolError(
                            f"target_params `{tp_val}` is not an active premise or known parameter point in Cone(G)"
                        )
                # Reject duplicate planned/running task on the same target (including within this batch).
                tkey = (gfp, target, p.get("target_params") or "")
                dup = self.st.all(
                    "SELECT task_id FROM tasks WHERE repo=? AND goal=? AND target=? AND "
                    "COALESCE(target_params,'')=? AND state IN ('planned','running')",
                    self.repo, gfp, target, p.get("target_params") or "")
                if dup or tkey in seen_batch:
                    raise ProtocolError(f"a planned or running task already targets `{target}`")
                seen_batch.add(tkey)
                tid = R.new_uuid()
                desc = {
                    "schema": "sigaba.task.v2",
                    "task_id": tid,
                    "goal": gfp,
                    "target": target,
                    "target_params": p.get("target_params"),
                    "target_bound": p.get("target_bound"),
                    "domain": domain,
                    "title": p.get("title", ""),
                    "scope": p.get("scope", ""),
                    "related": p.get("related", []),
                }
                if probs := R.validate("task", desc):
                    raise ProtocolError("invalid task proposal: " + "; ".join(probs))
                self.st.x(
                    "INSERT INTO tasks(task_id,repo,goal,domain,priority,target,target_params,target_bound,"
                    "descriptor,branch,state,created,updated) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)",
                    tid, self.repo, gfp, domain, int(p.get("priority", 3)), target,
                    desc.get("target_params"),
                    str(desc["target_bound"]) if desc.get("target_bound") is not None else None,
                    json.dumps(desc), f"research/{tid}", "planned", now, now)
                # Explicit orchestrator proposal resets any 12-hour stall timer on that target
                # (including primitive P4 timers keyed by canonical assumption_id).
                tp_val = desc.get("target_params")
                reset_prefixes = [f"{gfp}:{target}:"]
                if target.startswith("definition:"):
                    dpath = f"dag/Definitions/Def_{target.removeprefix('definition:')}.lean"
                    for aid in st.declared_assumptions.get(dpath, []):
                        reset_prefixes.append(f"{gfp}:{aid}:{tp_val}:" if tp_val else f"{gfp}:{aid}:")
                for k in list(timers):
                    if any(k.startswith(pref) for pref in reset_prefixes):
                        timers[k]["since"] = now
                accepted.append(desc)
            self.st.put(self._meta_key("stall_timers"), timers)
        return {"proposed": [d["task_id"] for d in accepted], "tasks": accepted}

    # -- next (dispatch with domain fairness + prefix-cached prompt) -----------------------------
    def next(self, minutes: int = DEFAULT_DISPATCH_MINUTES, provider: str = "claude") -> dict:
        if self.st.get("paused", False):
            raise ProtocolError("dispatches are paused (`sigaba pause --off` to resume)")
        now = self.clock()
        self._reconcile_abandoned_dispatches(now)
        deadline = now + minutes * 60
        grace_until = deadline + DEFAULT_GRACE_SECONDS
        deadline_iso = now_iso(deadline)
        lease_iso = now_iso(grace_until)

        # Atomically check `max_parallel`, claim one `planned` task, and reserve a collision-free
        # 64-bit dispatch ID BEFORE doing Git/GitHub I/O so concurrent `next()` calls serialize.
        with self.st.transaction():
            running = self.st.dispatches(
                "state IN ('pending','spawning','running') AND grace_until >= ?", now
            )
            max_p = self.max_parallel()
            if len(running) >= max_p:
                return {"status": "at_capacity", "running": len(running), "max_parallel": max_p}
            planned = self.st.tasks("repo=? AND state='planned'", self.repo)
            if not planned:
                return {"status": "empty", "running": len(running)}

            planned_domains = {t["domain"] for t in planned}
            chosen = planned[0]
            if len(planned_domains) == 2:
                if max_p == 1:
                    last_dom = self.st.get("last_domain")
                    prefer = "cryptanalysis" if last_dom == "design" else "design"
                    chosen = next((t for t in planned if t["domain"] == prefer), planned[0])
                else:
                    running_tids = [d["task_id"] for d in running]
                    running_doms = {self.st.task(rt)["domain"] for rt in running_tids if self.st.task(rt)}
                    slots_left = max_p - len(running)
                    if slots_left == 1 and len(running_doms) == 1:
                        missing = ({"design", "cryptanalysis"} - running_doms).pop()
                        chosen = next((t for t in planned if t["domain"] == missing), planned[0])

            tid = chosen["task_id"]
            desc = chosen["descriptor"]
            while True:
                dispatch_id = f"d_{R.new_uuid().replace('-', '')[:16]}"
                if self.st.dispatch(dispatch_id) is None:
                    break
            pfile = self.prompt_path(dispatch_id)
            cur = self.st.x(
                "UPDATE tasks SET state='running', updated=? WHERE task_id=? AND state='planned'",
                now, tid,
            )
            if cur.rowcount != 1:
                return {"status": "empty", "running": len(running)}
            self.st.x(
                "INSERT INTO dispatches(dispatch_id,task_id,provider,state,created,deadline,grace_until,prompt_file) "
                "VALUES(?,?,?,?,?,?,?,?)",
                dispatch_id, tid, provider, "pending", now, deadline, grace_until, str(pfile))
            self.st.put("last_domain", chosen["domain"])

        try:
            wt, branch = self.ensure_worktree(tid, desc)
            # Clear any leftover report.json from a prior dispatch so hooks don't immediately block.
            old_rp = wt / INBOX / "report.json"
            if old_rp.exists():
                arch = wt / INBOX / "reports"
                arch.mkdir(parents=True, exist_ok=True)
                shutil.move(str(old_rp), str(arch / f"stale-{int(now)}.json"))
            pr_num, pr_url = chosen["pr"], chosen["pr_url"]
            if pr_num is None:
                remote, prefix = self.ensure_push_remote()
                Git(wt)("push", "-u", remote, branch)
                existing_pr = self.gh.find_pr(branch)
                if existing_pr and existing_pr.get("state") == "OPEN":
                    pr_num, pr_url = existing_pr["number"], existing_pr["url"]
                    self.gh.comment(pr_num, f"{R.lease_marker(lease_iso)}\nResumed dispatch (deadline {deadline_iso}).")
                else:
                    body = (
                        f"{R.task_marker(tid)}\n"
                        f"{R.lease_marker(lease_iso)}\n\n"
                        f"Research task `{tid}` (`{desc['domain']}` on `{desc['target']}`).\n\n"
                        f"{R.render_block('task', desc)}\n"
                    )
                    pr = self.gh.create_pr(f"{prefix}{branch}", f"[{desc['domain']}] {desc['title']}",
                                           body, draft=True)
                    pr_num, pr_url = pr["number"], pr["url"]
            else:
                # Verify existing PR is still OPEN before resuming (Protocol §4.2).
                pr_obj = self.gh.view_pr(pr_num)
                if pr_obj.get("state") != "OPEN":
                    new_st = "merged" if pr_obj.get("state") == "MERGED" else "closed"
                    with self.st.transaction():
                        self.st.x("DELETE FROM dispatches WHERE dispatch_id=?", dispatch_id)
                        self.st.update_task(tid, state=new_st, updated=now, settled=now)
                    raise ProtocolError(
                        f"task `{tid}` PR #{pr_num} is already {pr_obj.get('state')}; run `sync` and dispatch a new task"
                    )
                # Refresh lease marker on resume.
                self.gh.comment(pr_num, f"{R.lease_marker(lease_iso)}\nResumed dispatch (deadline {deadline_iso}).")

            self.st.update_task(tid, worktree=str(wt), pr=pr_num, pr_url=pr_url, updated=now)
            ginfo = self.goal(desc["goal"]) if (self.base / ".git").exists() else None
            snaps = self.st.get(self._meta_key("goal_snapshots"), {})
            gsnap = snaps.get(desc["goal"], {"goal": desc["goal"], "cone": {}, "h_eff": {}})
            attempts_map = self.st.get(self._meta_key("shared_attempts"), {})
            prior = attempts_map.get(f"{desc['goal']}|{desc['target']}|{desc.get('target_params') or ''}", [])
            prompt_text = P.canonical_prompt(
                self, self.st.task(tid), dispatch_id, deadline_iso, ginfo or {}, gsnap, prior
            )
            pfile.write_text(prompt_text)
        except ProtocolError:
            raise
        except Exception:
            with self.st.transaction():
                self.st.x("DELETE FROM dispatches WHERE dispatch_id=?", dispatch_id)
                self.st.update_task(tid, state="planned", updated=self.clock())
            raise
        return {
            "status": "dispatched",
            "dispatch": dispatch_id,
            "task": tid,
            "pr": pr_num,
            "pr_url": pr_url,
            "deadline": deadline_iso,
            "spawn": P.spawn_descriptor(provider, dispatch_id),
        }

    # -- worker-verify ---------------------------------------------------------------------------
    def worker_verify(self, worktree_dir: Path) -> dict:
        wt = Path(worktree_dir).resolve()
        if not (wt / "dag").is_dir():
            raise ProtocolError(f"no dag/ directory in {wt}")
        gw = Git(wt)
        if gw("rev-parse", "--verify", "origin/main", check=False):
            mb = gw("merge-base", "origin/main", "HEAD", check=False).strip()
            base_ref = mb or "origin/main"
        else:
            base_ref = "HEAD"
        status_map = {"A": "added", "M": "modified", "D": "removed"}
        file_status: dict[str, str] = {}
        for line in gw("diff", "--no-renames", "--name-status", base_ref, "--", "dag/").splitlines():
            if not line.strip():
                continue
            parts = line.split("\t")
            code = parts[0][:1]
            rel = parts[-1].strip()
            file_status[rel] = status_map.get(code, "modified")
        for line in gw("ls-files", "--others", "--exclude-standard", "dag/").splitlines():
            rel = line.strip()
            if rel:
                file_status[rel] = "added"
        out_dir = wt / INBOX / "verify"
        shutil.rmtree(out_dir, ignore_errors=True)
        out_dir.mkdir(parents=True, exist_ok=True)
        new_dir = out_dir / "new"
        staged: list[str] = []
        for rel, st_str in sorted(file_status.items()):
            if st_str != "removed" and (wt / rel).is_file():
                dst = new_dir / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(wt / rel, dst)
                staged.append(rel)
                if rel.endswith(".lean"):
                    js = rel.removesuffix(".lean") + ".json"
                    if (wt / js).is_file() and not (new_dir / js).exists():
                        (new_dir / js).parent.mkdir(parents=True, exist_ok=True)
                        shutil.copyfile(wt / js, new_dir / js)
                        file_status.setdefault(js, "added")
        ver = {"ok": True, "items": []}
        pre_probs: list[str] = []
        if file_status:
            verify_base = self.base
            base_sha = gw("rev-parse", base_ref, check=False).strip()
            cur_base_sha = Git(self.base)("rev-parse", "HEAD", check=False).strip() if self.base.is_dir() else ""
            if base_sha and base_sha != cur_base_sha:
                arch = subprocess.run(["git", "-C", str(wt), "archive", base_sha], capture_output=True)
                if arch.returncode == 0:
                    snap_base = out_dir / "base"
                    snap_base.mkdir(parents=True, exist_ok=True)
                    with tarfile.open(fileobj=io.BytesIO(arch.stdout), mode="r:") as tf:
                        tf.extractall(snap_base)
                    verify_base = snap_base
            rows = [
                {"filename": rel, "status": st_str, "type": "blob", "mode": "100644",
                 "size": (new_dir / rel).stat().st_size if (new_dir / rel).is_file() else 0}
                for rel, st_str in sorted(file_status.items())
            ]
            pre = T.precheck(D.Dag(verify_base), rows, new_dir, self.gh.login(),
                             permission="admin",
                             records_dir=self.records if self.records.is_dir() else None)
            pre_probs = list(pre.get("problems") or [])
            if staged:
                ver = self.verifier(verify_base, new_dir, self.records if self.records.is_dir() else None, out_dir / "work")
        # Validate report.json if present.
        report_probs: list[str] = []
        rp = wt / INBOX / "report.json"
        if rp.exists():
            try:
                rep = json.loads(rp.read_text(encoding="utf-8"))
                report_probs = R.validate("report", rep)
            except (OSError, UnicodeDecodeError, json.JSONDecodeError) as e:
                report_probs = [f"invalid JSON: {e}"]
        return {"ok": bool(ver.get("ok")) and not pre_probs and not report_probs, "verify": ver,
                "precheck_problems": pre_probs, "report_problems": report_probs}

    # -- done (ingest worker report, verify, push, comment, summary note, ready) -----------------
    def done(self, task_id: str, transcript_path: Path | None = None,
             dispatch_id: str | None = None, keep_expired_binding: bool = False,
             preserve_cancelled: bool = False) -> dict:
        now = self.clock()
        claimed_dispatch_ids: list[str] = []
        prior_dispatch_states: dict[str, str] = {}
        with self.st.transaction():
            t = self.st.task(task_id)
            if t is None:
                raise ProtocolError(f"unknown task `{task_id}`")
            if t["repo"] != self.repo:
                raise ProtocolError(f"task `{t['task_id']}` belongs to repo `{t['repo']}`, not `{self.repo}`")
            if t["state"] != "running" and not (preserve_cancelled and t["state"] == "cancelled"):
                raise ProtocolError(f"task `{t['task_id']}` is in state `{t['state']}`, not `running`")
            tid = t["task_id"]
            if dispatch_id:
                d_one = self.st.dispatch(dispatch_id)
                active_ds = [d_one] if d_one else []
            else:
                active_ds = self.st.dispatches(
                    "task_id=? AND state IN ('pending','spawning','running','reported','finalizing')", tid
                )
            if any(d.get("state") == "finalizing" and now <= float(d.get("grace_until") or 0) for d in active_ds):
                raise ProtocolError(f"task `{tid}` is already being finalized by another process")
            for d in active_ds:
                prior_dispatch_states[d["dispatch_id"]] = d["state"]
                fin_lease = max(float(d.get("grace_until") or 0), now + 600)
                self.st.update_dispatch(d["dispatch_id"], state="finalizing", grace_until=fin_lease)
                claimed_dispatch_ids.append(d["dispatch_id"])
        desc = t["descriptor"]
        wt = Path(t["worktree"])
        try:
            return self._done_body(
                t, tid, desc, wt, now, active_ds, transcript_path, dispatch_id,
                keep_expired_binding, preserve_cancelled,
            )
        except Exception:
            if claimed_dispatch_ids:
                with self.st.transaction():
                    for did_c in claimed_dispatch_ids:
                        self.st.update_dispatch(did_c, state=prior_dispatch_states.get(did_c, "running"))
            raise

    def _done_body(self, t: dict, tid: str, desc: dict, wt: Path, now: float, active_ds: list[dict],
                   transcript_path: Path | None, dispatch_id: str | None,
                   keep_expired_binding: bool, preserve_cancelled: bool) -> dict:

        # 1. Read and validate report.json (invalid/missing -> unresolved).
        rp = wt / INBOX / "report.json"
        report_errors: list[str] = []
        report: dict | None = None
        if not rp.exists():
            report_errors = ["report.json is missing"]
        else:
            try:
                report = json.loads(rp.read_text(encoding="utf-8"))
                report_errors = R.validate("report", report)
            except (OSError, UnicodeDecodeError, json.JSONDecodeError) as e:
                report_errors = [f"report.json invalid: {e}"]
        if report_errors or report is None:
            report = _sanitize_report({
                "outcome": "unresolved",
                "summary": "Worker ended without a valid report: " + "; ".join(report_errors[:10]),
                "established": [],
                "attempted": [],
                "blockers": report_errors,
                "follow_ups": [],
                "files": [],
                "falsification": "skipped",
            })

        # 2. Validate reported file paths (containment, no symlinks, existence), refresh `main`
        # and `records` snapshots, verify cumulative branch additions against current `main`, and
        # commit ONLY the newly reported passing bytes via a clean Git index.
        gw = Git(wt)
        listed: list[str] = []
        missing_or_invalid: list[str] = []
        for f in report.get("files", []):
            src = _safe_worktree_dag_file(wt, f)
            if src is None:
                missing_or_invalid.append(f"invalid or unsafe reported path: {f}")
                continue
            if not src.is_file():
                missing_or_invalid.append(f"missing reported file: {f}")
                continue
            if f.endswith(".lean"):
                js = f.removesuffix(".lean") + ".json"
                if (wt / js).exists() or (wt / js).is_symlink():
                    if _safe_worktree_dag_file(wt, js) is None:
                        missing_or_invalid.append(f"invalid or unsafe paired metadata path: {js}")
                        continue
            listed.append(f)
        listed_set = set(listed)
        for f in listed:
            if f.endswith(".lean"):
                js = f.removesuffix(".lean") + ".json"
                js_safe = _safe_worktree_dag_file(wt, js)
                if js_safe is not None and js_safe.is_file():
                    listed_set.add(js)
        prior_branch_files: list[str] = []
        if gw("rev-parse", "--verify", "origin/main", check=False):
            mb = gw("merge-base", "origin/main", "HEAD", check=False).strip()
            if mb:
                prior_branch_files = [
                    rel.strip() for rel in gw(
                        "diff", "--no-renames", "--name-only", "--diff-filter=AM",
                        mb, "HEAD", "--", "dag/",
                    ).splitlines() if rel.strip()
                ]
        passing_files: list[str] = []
        new_assumptions: list[str] = []
        verified_bytes: dict[str, bytes] = {}
        failed_items: list[dict] = []
        verify_failed = bool(missing_or_invalid)
        if listed or prior_branch_files:
            self.update_base(fetch=True)
            self.update_records()
            out_dir = wt / INBOX / "done-verify"
            shutil.rmtree(out_dir, ignore_errors=True)
            new_dir = out_dir / "new"
            # Stage previously committed branch additions from HEAD so resumed dispatches that
            # import earlier commits on this PR (or finish with `files: []`) verify cleanly
            # against refreshed `main`.
            for rel in prior_branch_files:
                if rel in listed_set:
                    continue
                raw = subprocess.run(
                    ["git", "-C", str(wt), "show", f"HEAD:{rel}"],
                    capture_output=True,
                )
                if raw.returncode == 0:
                    dst = new_dir / rel
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.write_bytes(raw.stdout)
            for f in listed:
                src = _safe_worktree_dag_file(wt, f)
                assert src is not None
                dst = new_dir / f
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dst)
                js = f.removesuffix(".lean") + ".json"
                if f.endswith(".lean"):
                    js_src = _safe_worktree_dag_file(wt, js)
                    if js_src is not None and js_src.is_file():
                        shutil.copyfile(js_src, new_dir / js)
            pre_rows = [
                {"filename": p.relative_to(new_dir).as_posix(), "status": "added",
                 "type": "blob", "mode": "100644", "size": p.stat().st_size}
                for p in sorted(new_dir.rglob("*")) if p.is_file()
            ]
            pre_probs: list[str] = []
            if pre_rows:
                pre = T.precheck(
                    D.Dag(self.base), pre_rows, new_dir, self.gh.login(),
                    permission="admin",
                    records_dir=self.records if self.records.is_dir() else None,
                )
                pre_probs = list(pre.get("problems") or [])
                if pre_probs:
                    verify_failed = True
                    missing_or_invalid.extend(f"precheck: {p}" for p in pre_probs)
            try:
                ver = self.verifier(self.base, new_dir, self.records if self.records.is_dir() else None, out_dir)
            except VerificationError as e:
                ver = {"ok": False, "items": []}
                verify_failed = True
                missing_or_invalid.append(f"verifier error: {e}")
            failed_items = [it for it in ver.get("items", []) if it.get("status") not in PASS]
            verify_failed = verify_failed or (not ver.get("ok", True)) or bool(failed_items)
            pre_bad_paths = {p.split(":", 1)[0].strip() for p in pre_probs if ":" in p}
            for it in ver.get("items", []):
                p = it["path"]
                js = p.removesuffix(".lean") + ".json"
                if (it["status"] in PASS and p in listed_set
                        and p not in pre_bad_paths and js not in pre_bad_paths):
                    passing_files.append(p)
                    verified_bytes[p] = (new_dir / p).read_bytes()
                    if p.endswith(".lean") and (new_dir / js).is_file():
                        passing_files.append(js)
                        verified_bytes[js] = (new_dir / js).read_bytes()
                        try:
                            meta = json.loads(verified_bytes[js].decode("utf-8"))
                            if "assumption" in (meta.get("tags") or []):
                                new_assumptions.append(f"definition:{meta['name']}")
                        except Exception:
                            pass
        if verify_failed and report.get("outcome") == "done":
            errs = list(missing_or_invalid) + [
                f"verification failed: {it.get('path')} ({it.get('status')})" for it in failed_items
            ]
            if not errs:
                errs = ["verification failed"]
            report = dict(report)
            report["outcome"] = "unresolved"
            # Prepend verification diagnostics and cap at 50 so valid report fields stay intact.
            report["blockers"] = ([_clean_utf8(e)[:1000] for e in errs]
                                  + list(report.get("blockers") or []))[:50]
        report = _sanitize_report(report)
        if verified_bytes:
            self._commit_snapshot(gw, wt, verified_bytes, f"Verified files for task {tid[:8]}")
            remote, _ = self.ensure_push_remote()
            gw("push", remote, t["branch"])

        tag = dispatch_id or (active_ds[-1]["dispatch_id"] if active_ds else f"done-{int(now)}")

        # 3. Post one PR comment with the `sigaba-report-v1` block (idempotent across retries).
        if t["pr"]:
            marker = f"<!-- sigaba-report {tag} -->"
            existing_comments = self.gh.comments(t["pr"])
            if not any(marker in (c.get("body") or "") for c in existing_comments):
                self.gh.comment(t["pr"], f"### Worker report (`{report['outcome']}`)\n\n"
                                         f"{R.render_block('report', report)}\n\n"
                                         f"{marker}\n<!-- sigaba-report-at {now_iso(now)} -->\n")

        # 4. Handle outcome: done -> summary note + ready; unresolved -> planned; blocked -> blocked.
        # Keep `report.json` in place until all GitHub publication calls succeed so retries resume cleanly.
        outcome = report["outcome"]
        summary_path: str | None = None
        goal_on_main = self.goal(desc["goal"]) is not None if (self.base / ".git").exists() else True
        if outcome == "done" and not preserve_cancelled:
            slug = R.slugify(desc["title"])
            summary_path = f"dag/Notes/task-{tid[:8]}-{slug}.md"
            summary_block = {
                "schema": "sigaba.summary.v2",
                "task_id": tid,
                "goal": desc["goal"],
                "outcome": "done",
                "pr": t["pr"],
            }
            ref_set = {f"note:goal-{desc['goal']}", desc["target"]}
            if re.search(r"\bbackup\b", f"{desc.get('title', '')} {desc.get('scope', '')}", flags=re.I):
                for e in report.get("established") or []:
                    if isinstance(e, dict):
                        for rref in (e.get("refs") or []):
                            if isinstance(rref, str) and rref.startswith("prop:"):
                                ref_set.add(rref)
            refs = sorted(ref_set)
            note_text = "\n".join([
                "---",
                f"title: {R.goal_title_line(desc['title'])}",
                "tags: [research-summary]",
                f"refs: [{', '.join(refs)}]",
                "---",
                "",
                report["summary"],
                "",
                R.render_block("summary", summary_block),
                "",
            ])
            self._commit_snapshot(gw, wt, {summary_path: note_text.encode("utf-8")},
                                  f"Summary note for task {tid[:8]}")
            remote, _ = self.ensure_push_remote()
            gw("push", remote, t["branch"])
            if goal_on_main and t["pr"] and self.gh.view_pr(t["pr"]).get("isDraft"):
                self.gh.ready(t["pr"])

        # Commit local task state, follow-up assumption tasks, and dispatch completion atomically.
        usage = parse_transcript_usage(transcript_path)
        with self.st.transaction():
            if preserve_cancelled:
                pass
            elif outcome == "done":
                if goal_on_main:
                    self.st.update_task(tid, state="ready", outcome="done", updated=now)
                else:
                    self.st.update_task(tid, state="waiting_goal", outcome="done",
                                        reason="waiting for pending goal registration PR to merge", updated=now)
            elif outcome == "blocked":
                reason = "; ".join(report.get("blockers") or []) or report["summary"][:200]
                self.st.update_task(tid, state="blocked", outcome="blocked", reason=reason, updated=now)
            else:
                self.st.update_task(tid, state="planned", outcome="unresolved", updated=now)
            for adef in new_assumptions:
                self._enqueue_auto(
                    desc["goal"], 4, "cryptanalysis", adef,
                    f"Attack new assumption {adef}",
                    f"Analyze and attempt to break newly introduced assumption `{adef}`.",
                    related=[{"task": tid, "relation": "tests_assumption"}],
                )
            for d in active_ds:
                if keep_expired_binding and d.get("worker_id"):
                    self.st.update_dispatch(d["dispatch_id"], state="expired", usage=usage)
                else:
                    self.st.update_dispatch(d["dispatch_id"], state="done", ended=now, usage=usage)

        # Archive & clear report.json only after publication and DB updates succeed.
        if rp.exists():
            arch = wt / INBOX / "reports"
            arch.mkdir(parents=True, exist_ok=True)
            shutil.move(str(rp), str(arch / f"{tag}.json"))

        return {
            "task": tid,
            "outcome": outcome,
            "passing_files": sorted(set(passing_files)),
            "verification_failed": verify_failed,
            "failed_items": failed_items,
            "summary_note": summary_path,
            "report_errors": report_errors,
            "usage": usage,
        }

    def _commit_snapshot(self, gw: Git, wt: Path, files: dict[str, bytes], message: str) -> None:
        """Create a commit on `HEAD` containing ONLY `files` (exact verified bytes) on top of
        `HEAD`, using a clean temporary Git index so pre-staged or mutated worktree files never
        leak into the commit."""
        idx = wt / INBOX / f"tmp-index-{R.new_uuid()[:8]}"
        env = {**os.environ, "GIT_INDEX_FILE": str(idx)}
        try:
            gw("read-tree", "HEAD", env=env)
            for rel, data in sorted(files.items()):
                oid = run(["git", "-C", str(wt), "hash-object", "-w", "--stdin"],
                          input=data.decode("utf-8"), env=env).strip()
                gw("update-index", "--add", "--cacheinfo", f"100644,{oid},{rel}", env=env)
            tree = gw("write-tree", env=env).strip()
            head = gw.head()
            parent_tree = gw("rev-parse", "HEAD^{tree}").strip()
            if tree == parent_tree:
                return
            commit = gw("commit-tree", tree, "-p", head, "-m", message, env=env).strip()
            gw("update-ref", "HEAD", commit)
            # Keep worktree files in sync with the committed verified bytes.
            for rel, data in sorted(files.items()):
                p = wt / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(data)
            gw("reset", "--mixed", "HEAD")
        finally:
            idx.unlink(missing_ok=True)

    # -- resume, pause, stop, wait-gate, status, pr fetch, gc -----------------------------------
    def resume(self, task_id: str) -> dict:
        t = self.st.task(task_id)
        if t is None or t["repo"] != self.repo:
            raise ProtocolError(f"unknown task `{task_id}`")
        if t["state"] not in ("blocked", "unresolved", "planned"):
            raise ProtocolError(f"cannot resume task in state `{t['state']}`")
        self.st.update_task(t["task_id"], state="planned", reason=None, updated=self.clock())
        return {"task": t["task_id"], "state": "planned"}

    def pause(self, off: bool = False) -> dict:
        self.st.put("paused", not off)
        return {"paused": not off}

    def stop(self, task_id: str | None = None) -> dict:
        now = self.clock()
        where = "state IN ('pending','spawning','running')"
        args: tuple = ()
        if task_id:
            t = self.st.task(task_id)
            if t is None or t["repo"] != self.repo:
                raise ProtocolError(f"unknown task `{task_id}`")
            where += " AND task_id=?"
            args = (t["task_id"],)
        ds = self.st.dispatches(where, *args)
        for d in ds:
            self.st.update_dispatch(d["dispatch_id"], state="expired", deadline=now,
                                    grace_until=now + DEFAULT_GRACE_SECONDS)
        return {"expired": [d["dispatch_id"] for d in ds]}

    def wait_gate(self, timeout_minutes: int = 15, poll_seconds: int = 15) -> dict:
        deadline = self.clock() + timeout_minutes * 60
        ready_set: set[int] = {
            int(t["pr"]) for t in self.st.tasks("repo=? AND state='ready'", self.repo) if t["pr"]
        }
        snaps = self.st.get(self._meta_key("goal_snapshots"), {})
        for s in snaps.values():
            for pr_info in s.get("pending_ready_prs") or []:
                if pr_info.get("pr"):
                    ready_set.add(int(pr_info["pr"]))
        if not ready_set:
            open_prs, _ = self._parse_task_prs(self.gh.list_prs(state="open", limit=None), self.clock())
            for op in open_prs:
                if not op["is_draft"]:
                    ready_set.add(int(op["pr"]))
        ready_prs = sorted(ready_set)
        if not ready_prs:
            return {"status": "no_ready_prs"}
        while self.clock() < deadline:
            for pr_num in ready_prs:
                p = self.gh.view_pr(pr_num)
                if p["state"] in ("MERGED", "CLOSED"):
                    return {"status": p["state"].lower(), "pr": pr_num}
                if self._fresh_gate_rejection(pr_num, p) is not None:
                    return {"status": "rejected", "pr": pr_num}
            time.sleep(min(poll_seconds, max(1, int(deadline - self.clock()))))
        return {"status": "timeout", "waiting_prs": ready_prs}

    def status(self) -> dict:
        running = self.st.dispatches("state IN ('pending','spawning','running')")
        planned = self.st.tasks("repo=? AND state='planned'", self.repo)
        blocked = self.st.tasks("repo=? AND state='blocked'", self.repo)
        ready = self.st.tasks("repo=? AND state='ready'", self.repo)
        snaps = self.st.get(self._meta_key("goal_snapshots"), {})
        timers = self.st.get(self._meta_key("stall_timers"), {})
        now = self.clock()
        stalled = [k for k, v in timers.items() if (now - float(v["since"])) >= STALL_SECONDS]
        # Aggregate usage across completed dispatches.
        done_ds = self.st.dispatches("state='done' AND usage IS NOT NULL")
        tot_in = sum((d["usage"] or {}).get("input_tokens", 0) for d in done_ds)
        tot_cr = sum((d["usage"] or {}).get("cache_read_tokens", 0) for d in done_ds)
        tot_cc = sum((d["usage"] or {}).get("cache_creation_tokens", 0) for d in done_ds)
        tot_out = sum((d["usage"] or {}).get("output_tokens", 0) for d in done_ds)
        denom = tot_in + tot_cr + tot_cc
        return {
            "paused": bool(self.st.get("paused", False)),
            "max_parallel": self.max_parallel(),
            "running_dispatches": [{"dispatch": d["dispatch_id"], "task": d["task_id"],
                                    "state": d["state"], "deadline": now_iso(d["deadline"])}
                                   for d in running],
            "planned": len(planned),
            "ready": len(ready),
            "blocked": len(blocked),
            "stalled_targets": stalled,
            "goals": {fp: {"best_cost": s["cone"].get("best_cost"),
                           "leaves": len(s["cone"].get("leaves", [])),
                           "invalidated": len(s["cone"].get("invalidated_roots", [])),
                           "pending_ready_prs": s.get("pending_ready_prs", [])}
                      for fp, s in snaps.items()},
            "usage": {
                "dispatches": len(done_ds),
                "input_tokens": tot_in,
                "cache_read_tokens": tot_cr,
                "output_tokens": tot_out,
                "cache_hit_rate": round(tot_cr / denom, 4) if denom > 0 else 0.0,
            },
        }

    def pr_fetch(self, task_id: str, pr_number: int) -> dict:
        t = self.st.task(task_id)
        if t is None or t["repo"] != self.repo or not t.get("worktree"):
            raise ProtocolError(f"unknown task or missing worktree: `{task_id}`")
        deps_root = Path(t["worktree"]) / INBOX / "deps"
        deps_root.mkdir(parents=True, exist_ok=True)
        for attempt in range(2):
            pr = self.gh.view_pr(pr_number)
            head_oid = pr.get("headRefOid")
            is_pinned = isinstance(head_oid, str) and len(head_oid) >= 12
            rev_tag = head_oid[:12] if is_pinned else "head"
            dest = deps_root / f"pr-{pr_number}-{rev_tag}"
            if is_pinned and dest.is_dir():
                existing = sorted(p.relative_to(dest).as_posix() for p in dest.rglob("*") if p.is_file())
                return {"pr": pr_number, "head": head_oid, "dir": str(dest), "files": existing}
            tmp_dest = deps_root / f".tmp-pr-{pr_number}-{R.new_uuid()[:8]}"
            tmp_dest.mkdir(parents=True, exist_ok=True)
            try:
                fetched = []
                for f in self.gh.pr_files(pr_number):
                    fn = f.get("filename", "")
                    if not D.classify(fn):
                        continue
                    p = tmp_dest / fn
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_bytes(self.gh.blob(f["sha"]))
                    fetched.append(fn)
                if self.gh.view_pr(pr_number).get("headRefOid") != head_oid:
                    shutil.rmtree(tmp_dest, ignore_errors=True)
                    if attempt == 0:
                        continue
                    raise RemoteError(f"PR #{pr_number} head moved during fetch")
                try:
                    tmp_dest.rename(dest)
                except OSError:
                    shutil.rmtree(tmp_dest, ignore_errors=True)
                    if not dest.is_dir():
                        raise
                return {"pr": pr_number, "head": head_oid, "dir": str(dest), "files": fetched}
            except Exception:
                shutil.rmtree(tmp_dest, ignore_errors=True)
                raise
        raise RemoteError(f"PR #{pr_number} head moved during fetch")

    def gc(self, dry_run: bool = False, retention_days: float = 1.0) -> dict:
        now = self.clock()
        cutoff = now - retention_days * 86400
        settled = self.st.tasks("repo=? AND state IN ('merged','closed','cancelled')", self.repo)
        cleaned_stages: list[str] = []
        pruned_rows: list[str] = []
        for t in settled:
            wt = Path(t["worktree"]) if t.get("worktree") else None
            if wt and wt.exists():
                # Preserve source worktree & any unpublished local files; remove only ephemeral
                # build and verification stage directories (§9).
                for stage in (wt / INBOX / "verify", wt / INBOX / "done-verify", wt / ".lake"):
                    if stage.exists():
                        if not dry_run:
                            shutil.rmtree(stage, ignore_errors=True)
                        cleaned_stages.append(str(stage))
            settled_ts = t.get("settled") if t.get("settled") is not None else t.get("updated")
            if settled_ts is not None and float(settled_ts) < cutoff:
                # Preserve tasks that still have an active/expired bound worker dispatch until Stop.
                bound_alive = self.st.dispatches(
                    "task_id=? AND state != 'done' AND worker_id IS NOT NULL", t["task_id"]
                )
                if bound_alive:
                    continue
                if not dry_run:
                    self.st.x("DELETE FROM dispatches WHERE task_id=?", t["task_id"])
                    self.st.x("DELETE FROM tasks WHERE task_id=?", t["task_id"])
                pruned_rows.append(t["task_id"])
        return {"dry_run": dry_run, "cleaned_stages": cleaned_stages, "pruned_tasks": pruned_rows}


PLUGIN_INSTALL = """**Installed as a plugin.** The controller and the Lean core live in `~/.sigaba/`. If
`~/.sigaba/bin/sigaba` does not exist yet, install them first (it clones and builds the core; this
takes a while the first time): in Claude Code run `"${CLAUDE_PLUGIN_ROOT}/scripts/sigaba" install`;
in Codex and Antigravity the same script is `scripts/sigaba` in this plugin's directory (two
levels above this `SKILL.md`). `... upgrade` moves to the plugin's current core revision. The core's documents named
below are under `~/.sigaba/core/`."""


def plugin_text(rel: str, text: str) -> str:
    """A skill file as the plugin ships it: commands and links point at the installed core
    (`~/.sigaba/core`, the shim `~/.sigaba/bin/sigaba`) instead of the core checkout."""
    text = text.replace('SR="python3 python/sigaba_research.py"', 'SR="$HOME/.sigaba/bin/sigaba"')
    text = text.replace("python3 python/sigaba_research.py", "~/.sigaba/bin/sigaba")
    text = text.replace("python3 python/", "python3 ~/.sigaba/core/python/")
    text = text.replace("](../../../../", "](~/.sigaba/core/").replace("](../../../",
                                                                       "](~/.sigaba/core/")
    text = text.replace("grep -v '^#' DAG_REPO_URL", "grep -v '^#' ~/.sigaba/core/DAG_REPO_URL")
    return text.replace("<!-- plugin:install -->", PLUGIN_INSTALL)


def skill_targets() -> dict[Path, dict[str, bytes]]:
    src = CORE / ".claude" / "skills"
    files = {str(p.relative_to(src)): p.read_bytes() for p in sorted(src.rglob("*"))
             if p.is_file()}
    plug = {k: (plugin_text(k, v.decode()).encode() if k.endswith(".md") else v)
            for k, v in files.items()}
    return {CORE / ".agents" / "skills": files, CORE / "plugin" / "skills": plug}


def skills_diff() -> list[str]:
    out = []
    for dst, want in skill_targets().items():
        have = {str(p.relative_to(dst)): p.read_bytes() for p in sorted(dst.rglob("*"))
                if p.is_file()} if dst.is_dir() else {}
        for f in sorted(set(want) | set(have)):
            if want.get(f) != have.get(f):
                out.append(str((dst / f).relative_to(CORE)))
    return out


def skills_sync() -> list[str]:
    changed = skills_diff()
    for dst, want in skill_targets().items():
        if dst.exists():
            shutil.rmtree(dst)
        for f, b in want.items():
            (dst / f).parent.mkdir(parents=True, exist_ok=True)
            (dst / f).write_bytes(b)
    return changed
