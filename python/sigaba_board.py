#!/usr/bin/env python3
"""sigaba board: deterministic research board for AI agents and humans.

Reads a DAG checkout (main + optional records), optional live GitHub Open PRs,
and local worker status files to produce:
  - Compact Markdown (default, for AI agents)
  - Canonical JSON (--json)
  - A zero-dependency local live Web UI (--serve) for humans

Examples:
    python3 python/sigaba_board.py --dag ../SigabaPark
    python3 python/sigaba_board.py --dag ../SigabaPark --json
    python3 python/sigaba_board.py --dag ../SigabaPark --serve --port 8787
    python3 python/sigaba_board.py --demo --serve
"""

from __future__ import annotations

import argparse
import datetime as dt
import fcntl
import hashlib
import html
import http.server
import json
import os
import re
import secrets
import subprocess
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import dag as D  # noqa: E402

DEFAULT_STATE_DIR = Path(os.environ.get("SIGABA_HOME", "~/.sigaba")).expanduser() / "unhobbled"


def resolve_state_dir(dag_dir: Path | None = None, state_dir: Path | None = None) -> Path:
    """Resolve the local state directory, scoped per DAG checkout unless --state-dir is explicit."""
    if state_dir is not None:
        return Path(state_dir).expanduser().resolve()
    if dag_dir is not None:
        resolved = Path(dag_dir).expanduser().resolve()
        slug = re.sub(r"[^A-Za-z0-9_.-]+", "-", resolved.name).strip("-") or "dag"
        digest = hashlib.sha256(str(resolved).encode("utf-8")).hexdigest()[:8]
        return (DEFAULT_STATE_DIR / "dags" / f"{slug}-{digest}").resolve()
    return DEFAULT_STATE_DIR.resolve()


def _utc_now() -> str:
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _git_head(dag_dir: Path) -> str:
    try:
        r = subprocess.run(
            ["git", "rev-parse", "--short", "HEAD"],
            cwd=dag_dir,
            capture_output=True,
            text=True,
            timeout=5,
        )
        return r.stdout.strip() if r.returncode == 0 else "unknown"
    except Exception:
        return "unknown"


def _load_default_env(dag_dir: Path) -> dict[str, Any]:
    # Support both new meta/config.json and legacy env/environments.json.
    cfg_path = dag_dir / "meta" / "config.json"
    if cfg_path.exists():
        cfg = json.loads(cfg_path.read_text())
        if isinstance(cfg.get("env"), dict):
            return cfg["env"]
    env_path = dag_dir / "env" / "environments.json"
    if env_path.exists():
        envs = json.loads(env_path.read_text()).get("environments", [])
        for e in envs:
            if e.get("state") == "default":
                return e
        if envs:
            return envs[0]
    return {"id": "default", "std": None}


def _fetch_open_prs(repo: str | None) -> list[dict[str, Any]]:
    if not repo:
        return []
    cmd = [
        "gh",
        "pr",
        "list",
        "-R",
        repo,
        "--state",
        "open",
        "--limit",
        "50",
        "--json",
        "number,title,isDraft,headRefName,baseRefName,headRefOid,author,updatedAt,statusCheckRollup",
    ]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=15)
        if r.returncode != 0:
            return []
        raw = json.loads(r.stdout)
    except Exception:
        return []
    prs = []
    for item in raw:
        checks = item.get("statusCheckRollup") or []
        decide = "pending"
        is_stacked = (item.get("baseRefName") or "main") != "main"
        expected_ctx = "sigaba/gate-stacked" if is_stacked else "sigaba/gate"
        for c in checks:
            name = c.get("context") or c.get("name") or ""
            if name == expected_ctx:
                concl = (c.get("state") or c.get("conclusion") or "").lower()
                if concl in ("success",):
                    decide = "passing"
                elif concl in ("failure", "cancelled", "timed_out", "error"):
                    decide = "failed"
                else:
                    decide = "running"
        prs.append({
            "number": item["number"],
            "title": item["title"],
            "draft": bool(item.get("isDraft")),
            "branch": item.get("headRefName", ""),
            "base": item.get("baseRefName", "main"),
            "sha": (item.get("headRefOid") or "")[:12],
            "author": (item.get("author") or {}).get("login", ""),
            "updated_at": item.get("updatedAt", ""),
            "ci": decide,
        })
    return prs


def _load_workers(state_dir: Path) -> list[dict[str, Any]]:
    wdir = state_dir / "workers"
    if not wdir.exists():
        return []
    workers = []
    for p in sorted(wdir.glob("*.json")):
        try:
            data = json.loads(p.read_text())
            if isinstance(data, dict):
                workers.append(data)
        except Exception:
            continue
    return workers


def _proc_identity(pid: int) -> tuple[str | None, str | None, str | None]:
    """Return `(state, start_time_ticks, pid_ns)` from Linux /proc if available."""
    state: str | None = None
    start_time: str | None = None
    pid_ns: str | None = None
    stat_path = Path(f"/proc/{pid}/stat")
    if stat_path.exists():
        try:
            txt = stat_path.read_text()
            rparen = txt.rfind(")")
            if rparen != -1:
                fields = txt[rparen + 2 :].split()
                if fields:
                    state = fields[0]
                # Field 22 in /proc/<pid>/stat is starttime (index 19 after comm/state split).
                if len(fields) > 19:
                    start_time = fields[19]
        except OSError:
            pass
    ns_path = Path(f"/proc/{pid}/ns/pid")
    if ns_path.exists():
        try:
            pid_ns = os.readlink(ns_path)
        except OSError:
            pass
    return state, start_time, pid_ns


def _pid_alive(
    pid: int | None,
    *,
    expected_start_time: str | None = None,
    expected_pid_ns: str | None = None,
) -> bool:
    if not pid or pid <= 0:
        return False
    # If recorded in another PID namespace, a matching numeric PID here is not the same process.
    if expected_pid_ns:
        _, _, my_ns = _proc_identity(os.getpid())
        if my_ns and my_ns != expected_pid_ns:
            return False
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        pass
    except OSError:
        return False
    state, start_time, pid_ns = _proc_identity(pid)
    if state == "Z":
        return False
    if expected_pid_ns and pid_ns and pid_ns != expected_pid_ns:
        return False
    if expected_start_time and start_time and start_time != expected_start_time:
        return False
    return True


def _lock_is_held(state_dir: Path) -> bool:
    """Probe orchestrator.lock read-only with LOCK_SH|LOCK_NB (works even on read-only files/FS)."""
    lp = state_dir / "orchestrator.lock"
    if not lp.exists():
        return False
    try:
        with lp.open("rb") as fh:
            try:
                fcntl.flock(fh.fileno(), fcntl.LOCK_SH | fcntl.LOCK_NB)
            except BlockingIOError:
                return True
            else:
                fcntl.flock(fh.fileno(), fcntl.LOCK_UN)
                return False
    except OSError:
        return False


def _load_orchestrator(state_dir: Path) -> dict[str, Any] | None:
    p = state_dir / "orchestrator.json"
    if not p.exists():
        return None
    try:
        data = json.loads(p.read_text())
    except Exception:
        return None
    if not isinstance(data, dict):
        return None
    out = dict(data)
    terminal = out.get("status") in ("stopped", "crashed", "dead")
    has_identity = bool(out.get("proc_start_time") and out.get("pid_ns"))
    pid_ok = (
        _pid_alive(
            out.get("pid"),
            expected_start_time=out.get("proc_start_time"),
            expected_pid_ns=out.get("pid_ns"),
        )
        if (has_identity and not terminal)
        else False
    )
    lock_ok = _lock_is_held(state_dir)
    alive = lock_ok or pid_ok
    out["alive"] = alive
    out["same_pid_ns"] = bool(lock_ok and pid_ok)
    if not alive and out.get("status") in ("running", "paused", "starting", "backoff"):
        out["status"] = "stopped" if out.get("control") == "stop" else "dead"
    return out


def _load_policy(state_dir: Path) -> str:
    p = state_dir / "policy.md"
    if p.exists():
        return p.read_text()
    return ""


def _recent_notes(dag_dir: Path, limit: int = 10) -> list[dict[str, str]]:
    ndir = dag_dir / "dag" / "Notes"
    if not ndir.exists():
        return []
    files = sorted(ndir.glob("*.md"), key=lambda x: x.stat().st_mtime, reverse=True)[:limit]
    out = []
    for p in files:
        text = p.read_text(errors="replace")
        title = p.stem
        try:
            meta, body = D.front_matter(text)
            if isinstance(meta, dict) and meta.get("title"):
                title = str(meta["title"])
        except Exception:
            body = text
        first_line = ""
        for line in body.splitlines():
            s = line.strip().lstrip("#").strip()
            if s:
                first_line = s[:140]
                break
        out.append({"file": p.name, "title": title, "excerpt": first_line})
    return out


def _load_records_from_git(dag_dir: Path) -> dict[str, list[dict[str, Any]]]:
    """Read `<env>.jsonl` files directly from the `records` or `origin/records` git branch."""
    for ref in ("records", "origin/records"):
        r = subprocess.run(
            ["git", "ls-tree", "-r", "--name-only", ref],
            cwd=dag_dir,
            capture_output=True,
            text=True,
            timeout=10,
        )
        if r.returncode != 0:
            continue
        out: dict[str, list[dict[str, Any]]] = {}
        for name in r.stdout.splitlines():
            name = name.strip()
            if not name.endswith(".jsonl"):
                continue
            show = subprocess.run(
                ["git", "show", f"{ref}:{name}"],
                cwd=dag_dir,
                capture_output=True,
                text=True,
                timeout=15,
            )
            if show.returncode != 0:
                continue
            env_id = Path(name).stem
            out[env_id] = [json.loads(line) for line in show.stdout.splitlines() if line.strip()]
        if out:
            return out
    return {}


def compute_board(
    dag_dir: Path | None,
    records_dir: Path | None = None,
    repo: str | None = None,
    state_dir: Path = DEFAULT_STATE_DIR,
    include_gh: bool = True,
) -> dict[str, Any]:
    """Compute the deterministic research board from DAG, records, PRs, and local workers."""
    board: dict[str, Any] = {
        "schema": "sigaba.board.v1",
        "generated_at": _utc_now(),
        "repo": repo or "",
        "head": _git_head(dag_dir) if dag_dir and dag_dir.exists() else "none",
        "summary": {},
        "primitives": [],
        "assumptions": [],
        "open_leaves": [],
        "open_prs": _fetch_open_prs(repo) if include_gh else [],
        "workers": _load_workers(state_dir),
        "orchestrator": _load_orchestrator(state_dir),
        "notes": _recent_notes(dag_dir) if dag_dir and dag_dir.exists() else [],
        "policy": _load_policy(state_dir),
    }
    if not dag_dir or not (dag_dir / "dag").exists():
        return board

    d = D.Dag(dag_dir)
    recs = (
        D.read_records(records_dir)
        if records_dir and records_dir.exists()
        else _load_records_from_git(dag_dir)
    )
    env = _load_default_env(dag_dir)
    active_env_id = env.get("id", "default")
    historical_envs = {k: len(v) for k, v in sorted(recs.items()) if k != active_env_id and v}
    st = D.status(d, recs, env)
    h_eff = D.effective_strengths(st)
    subs = D.submission_states(st, h_eff)

    counts = {"Proved": 0, "Disproved": 0, "Open": 0}
    for info in st.props.values():
        s_val = info.get("status")
        if s_val in counts:
            counts[s_val] += 1
    board["summary"] = {
        "env": active_env_id,
        "records": len(recs.get(active_env_id, [])),
        "historical_records": historical_envs,
        "definitions": len(d.by_kind("definition")),
        "solutions": len(d.by_kind("solution")),
        **counts,
    }

    # Include primitive/assumption definitions tagged in Def_*.json even before structured claims exist.
    tagged_primitives = [
        n.name for n in d.by_kind("definition") if "primitive" in (n.meta.get("tags") or [])
    ]
    tagged_assumptions = [
        n.name for n in d.by_kind("definition") if "assumption" in (n.meta.get("tags") or [])
    ]

    # Group submissions by primitive_id.
    by_prim: dict[str, list[dict[str, Any]]] = {pid: [] for pid in tagged_primitives}
    for s in subs:
        pid = s.get("primitive_id") or "default"
        by_prim.setdefault(pid, []).append(s)

    for pid, psubs in sorted(by_prim.items()):
        best_n, best_s = D.best_valid_cost(psubs, pid)
        open_roots = [s["prop"] for s in psubs if s["status"] == "Open" and s["valid_now"]]
        leaves = D.open_leaves(st, open_roots) if open_roots else []
        board["primitives"].append({
            "primitive_id": pid,
            "best_cost": best_n,
            "best_submission": best_s["prop"] if best_s else None,
            "submissions": sorted(
                psubs,
                key=lambda x: (not x["valid_now"], x["status"] != "Proved", x["N"] if x["N"] is not None else 10**18),
            ),
            "open_leaves": leaves,
        })
        board["open_leaves"].extend(leaves)

    # Summarize assumptions and which live submissions depend on them.
    live_usage: dict[tuple[str, str], list[dict[str, Any]]] = {}
    for s in subs:
        if s["valid_now"] and s["status"] in ("Proved", "Open"):
            for prem in s.get("premises") or []:
                key = (prem.get("assumption_id") or "", prem.get("p_id") or "")
                if key[0]:
                    live_usage.setdefault(key, []).append({
                        "submission": s["prop"],
                        "status": s["status"],
                        "required_k": prem.get("k"),
                    })

    all_keys = sorted(set(h_eff.keys()) | set(live_usage.keys()))
    seen_assumps = {a_id for a_id, _ in all_keys}
    for a_id, p_id in all_keys:
        eff = h_eff.get((a_id, p_id), {})
        h0 = st.initial_strengths.get((a_id, p_id))
        board["assumptions"].append({
            "assumption_id": a_id,
            "p_id": p_id,
            "initial_bits": h0,
            "effective_bits": eff.get("bits", h0),
            "bounded_by": eff.get("by", []),
            "used_by": live_usage.get((a_id, p_id), []),
        })
    for a_name in sorted(tagged_assumptions):
        if a_name not in seen_assumps:
            board["assumptions"].append({
                "assumption_id": a_name,
                "p_id": "default",
                "initial_bits": None,
                "effective_bits": None,
                "bounded_by": [],
                "used_by": [],
            })

    if not board["open_leaves"] and st.props:
        all_open = [p for p, info in st.props.items() if info.get("status") == "Open"]
        board["open_leaves"] = D.open_leaves(st, all_open)[:30]
    else:
        board["open_leaves"] = sorted(set(board["open_leaves"]))
    return board


def demo_board(state_dir: Path = DEFAULT_STATE_DIR) -> dict[str, Any]:
    """Synthetic board for previewing CLI output and the local Web UI."""
    return {
        "schema": "sigaba.board.v1",
        "generated_at": _utc_now(),
        "repo": "MachinaIO/SigabaPark",
        "head": "8f3a1c2",
        "primitives": [
            {
                "primitive_id": "PE_BranchingProgram",
                "best_cost": 27,
                "best_submission": "ExpLUT_v2.submission_spec",
                "submissions": [
                    {
                        "prop": "ExpLUT_v2.submission_spec",
                        "N": 27,
                        "status": "Proved",
                        "valid_now": True,
                        "invalidated_by": [],
                        "premises": [{"assumption_id": "CircularRingLWE", "p_id": "n", "k": 128}],
                    },
                    {
                        "prop": "RingBTVW.submission_spec",
                        "N": 49,
                        "status": "Proved",
                        "valid_now": True,
                        "invalidated_by": [],
                        "premises": [{"assumption_id": "RingLWE_Std", "p_id": "n", "k": 80}],
                    },
                    {
                        "prop": "ExpLUT_v3.submission_spec",
                        "N": 21,
                        "status": "Open",
                        "valid_now": True,
                        "invalidated_by": [],
                        "premises": [{"assumption_id": "CircularRingLWE", "p_id": "n", "k": 128}],
                    },
                    {
                        "prop": "ToyScheme.submission_spec",
                        "N": 12,
                        "status": "Proved",
                        "valid_now": False,
                        "invalidated_by": ["Attack_Toy_c40"],
                        "premises": [{"assumption_id": "ToyAssumption", "p_id": "n", "k": 128}],
                    },
                ],
                "open_leaves": [
                    "ExpLUT_v3.Hybrid2_Indist",
                    "ExpLUT_v3.CostBound_n21",
                ],
            }
        ],
        "assumptions": [
            {
                "assumption_id": "CircularRingLWE",
                "p_id": "n",
                "initial_bits": 128,
                "effective_bits": 128,
                "bounded_by": ["initial"],
                "used_by": [
                    {"submission": "ExpLUT_v2.submission_spec", "status": "Proved", "required_k": 128},
                    {"submission": "ExpLUT_v3.submission_spec", "status": "Open", "required_k": 128},
                ],
            },
            {
                "assumption_id": "RingLWE_Std",
                "p_id": "n",
                "initial_bits": 128,
                "effective_bits": 96,
                "bounded_by": ["DualAttack_96"],
                "used_by": [
                    {"submission": "RingBTVW.submission_spec", "status": "Proved", "required_k": 80},
                ],
            },
            {
                "assumption_id": "ToyAssumption",
                "p_id": "n",
                "initial_bits": 128,
                "effective_bits": 40,
                "bounded_by": ["Attack_Toy_c40"],
                "used_by": [],
            },
        ],
        "open_leaves": [
            "ExpLUT_v3.Hybrid2_Indist",
            "ExpLUT_v3.CostBound_n21",
        ],
        "open_prs": [
            {
                "number": 41,
                "title": "Add ExpLUT_v3 sketch (target N=21)",
                "draft": False,
                "branch": "design/explut-v3-sketch",
                "base": "main",
                "sha": "a1b2c3d4e5f6",
                "author": "agent-design",
                "updated_at": _utc_now(),
                "ci": "passing",
            },
            {
                "number": 42,
                "title": "Prove ExpLUT_v3.Hybrid2_Indist (stacked on #41)",
                "draft": True,
                "branch": "design/explut-v3-hybrid2",
                "base": "design/explut-v3-sketch",
                "sha": "b2c3d4e5f6a1",
                "author": "agent-design",
                "updated_at": _utc_now(),
                "ci": "running",
            },
            {
                "number": 43,
                "title": "Subfield lattice attack attempt on CircularRingLWE",
                "draft": True,
                "branch": "crypto/circular-subfield",
                "base": "main",
                "sha": "c3d4e5f6a1b2",
                "author": "agent-crypto",
                "updated_at": _utc_now(),
                "ci": "pending",
            },
        ],
        "workers": _load_workers(state_dir) or [
            {
                "slot": "design-1",
                "role": "design",
                "status": "running",
                "iteration": 14,
                "branch": "design/explut-v3-hybrid2",
                "started_at": _utc_now(),
                "last_note": "Working asynchronously on Hybrid2_Indist stacked on PR #41",
            },
            {
                "slot": "crypto-1",
                "role": "cryptanalysis",
                "status": "running",
                "iteration": 19,
                "branch": "crypto/circular-subfield",
                "started_at": _utc_now(),
                "last_note": "Testing norm-based subfield reduction against CircularRingLWE",
            },
        ],
        "orchestrator": _load_orchestrator(state_dir) or {
            "provider": "claude",
            "status": "running",
            "alive": True,
            "pid": 4242,
            "iteration": 19,
            "session_turns": 6,
            "consecutive_no_delta": 0,
            "heartbeat_at": _utc_now(),
            "last_summary": "Design stacked PR #41 on ExpLUT_v3; Cryptanalysis running subfield attack.",
        },
        "notes": [
            {
                "file": "2026-12-10-subfield-attack-deadend.md",
                "title": "Subfield reduction barrier at k=110",
                "excerpt": "Norm-based subfield reduction hits a geometric barrier around k=110; try dual-BKZ hybrid next.",
            },
            {
                "file": "2026-12-10-explut-matrix-compression.md",
                "title": "ExpLUT matrix compression sketch",
                "excerpt": "Compressing KeyGen evaluation matrices drops total degree from 27 to 21.",
            },
        ],
        "policy": _load_policy(state_dir) or "Prioritize breaking CircularRingLWE below 128 bits and closing ExpLUT_v3 open leaves.",
    }


def render_markdown(board: dict[str, Any]) -> str:
    """Render a compact, single-screen Markdown board for AI agents.

    Ordered strictly from most static to most volatile (primitives & standings first,
    policy / open PRs / active workers / HEAD & timestamp last) to maximize prompt
    prefix-cache hit rates when included in agent contexts.
    """
    lines = [
        f"# Sigaba Board ({board.get('repo') or 'local'})",
        "",
        "## 1. Primitives & Best Valid Cost (Design AI)",
    ]
    if not board["primitives"]:
        lines.append("- (no primitive submissions recorded yet)")
    for p in board["primitives"]:
        best = p["best_cost"]
        best_s = p["best_submission"] or "none"
        lines.append(f"- **{p['primitive_id']}** — Best valid `N*`: **{best if best is not None else '∞'}** (`{best_s}`)")
        for s in p["submissions"]:
            tag = "VALID" if s["valid_now"] else f"INVALIDATED by {', '.join(s['invalidated_by'])}"
            lines.append(f"  - `{s['prop']}`: N={s['N']} [{s['status']}, {tag}]")
        if p["open_leaves"]:
            lines.append("  - Open leaves: " + ", ".join(f"`{x}`" for x in p["open_leaves"]))
    lines.append("")

    lines.append("## 2. Assumptions & Effective Strength (Cryptanalysis AI)")
    if not board["assumptions"]:
        lines.append("- (no assumptions recorded yet)")
    else:
        lines.append("| Assumption | Param | H₀ | H_eff | Used by live submissions (req k) | Bounded by |")
        lines.append("| --- | --- | --- | --- | --- | --- |")
        for a in board["assumptions"]:
            used = ", ".join(f"{u['submission']} (k={u['required_k']})" for u in a["used_by"]) or "none"
            by = ", ".join(a["bounded_by"]) or "initial"
            lines.append(
                f"| `{a['assumption_id']}` | `{a['p_id']}` | {a['initial_bits']} | **{a['effective_bits']}** | {used} | {by} |"
            )
    lines.append("")

    lines.append("## 3. Recent Notes")
    if not board["notes"]:
        lines.append("- (none)")
    for n in board["notes"][:8]:
        lines.append(f"- `{n['file']}` — **{n['title']}**: {n['excerpt']}")
    lines.append("")

    if board.get("policy"):
        lines += ["## 4. Policy", board["policy"].strip(), ""]

    lines.append("## 5. Open PRs (Asynchronous / Stacked Work)")
    if not board["open_prs"]:
        lines.append("- (none)")
    for pr in board["open_prs"]:
        kind = "Draft" if pr["draft"] else "Ready"
        stack = f" (stacked on `{pr['base']}`)" if pr.get("base") and pr["base"] != "main" else ""
        lines.append(f"- **PR #{pr['number']}** [{kind}, CI: {pr['ci']}]{stack}: {pr['title']} (`{pr['branch']}`)")
    lines.append("")

    if board["workers"]:
        lines.append("## 6. Active Workers")
        for w in board["workers"]:
            lines.append(
                f"- **{w.get('slot', '?')}** ({w.get('role', '?')}, {w.get('status', '?')}, iter {w.get('iteration', 0)}): "
                f"{w.get('last_note', '')}"
            )
        lines.append("")

    orch = board.get("orchestrator")
    if isinstance(orch, dict):
        lines.append("## 7. Dedicated Orchestrator")
        lines.append(
            f"- Status: **{orch.get('status', '?')}** (alive={orch.get('alive', False)}, "
            f"provider=`{orch.get('provider', '?')}`, pid={orch.get('pid', '?')}, "
            f"iter={orch.get('iteration', 0)}, no_delta_streak={orch.get('consecutive_no_delta', 0)})"
        )
        if orch.get("goal"):
            lines.append(f"- Goal: {str(orch['goal'])[:240]}")
        if orch.get("last_error"):
            lines.append(f"- Last error: {str(orch['last_error'])[:240]}")
        if orch.get("last_summary"):
            lines.append(f"- Last summary: {str(orch['last_summary'])[:240]}")
        lines.append("")

    lines.append(f"_Snapshot: HEAD `{board.get('head', 'unknown')}` at {board.get('generated_at', '')}_")
    return "\n".join(lines) + "\n"


DASHBOARD_HTML = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>Sigaba Board</title>
<style>
  :root {
    --bg: #0d1117; --panel: #161b22; --border: #30363d;
    --text: #e6edf3; --muted: #8b949e; --accent: #58a6ff;
    --ok: #3fb950; --warn: #d29922; --bad: #f85149;
  }
  * { box-sizing: border-box; }
  body { margin: 0; font: 14px/1.5 -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; background: var(--bg); color: var(--text); }
  header { display: flex; justify-content: space-between; align-items: center; padding: 14px 20px; border-bottom: 1px solid var(--border); background: var(--panel); }
  header h1 { margin: 0; font-size: 18px; }
  .meta { color: var(--muted); font-size: 12px; }
  main { max-width: 1280px; margin: 0 auto; padding: 18px; display: grid; grid-template-columns: repeat(auto-fit, minmax(380px, 1fr)); gap: 16px; }
  .card { background: var(--panel); border: 1px solid var(--border); border-radius: 8px; padding: 14px 16px; }
  .card.wide { grid-column: 1 / -1; }
  .card h2 { margin: 0 0 10px; font-size: 15px; color: var(--accent); display: flex; justify-content: space-between; }
  table { width: 100%; border-collapse: collapse; font-size: 13px; }
  th, td { text-align: left; padding: 6px 8px; border-bottom: 1px solid var(--border); }
  th { color: var(--muted); font-weight: 600; }
  .badge { display: inline-block; padding: 1px 7px; border-radius: 999px; font-size: 11px; font-weight: 600; }
  .ok { background: rgba(63,185,80,.15); color: var(--ok); }
  .warn { background: rgba(210,153,34,.15); color: var(--warn); }
  .bad { background: rgba(248,81,73,.15); color: var(--bad); }
  .muted { color: var(--muted); }
  code { background: #0b0f14; padding: 1px 5px; border-radius: 4px; font-size: 12px; }
  textarea { width: 100%; min-height: 76px; background: #0b0f14; color: var(--text); border: 1px solid var(--border); border-radius: 6px; padding: 8px; font: 13px/1.4 monospace; }
  button { margin-top: 8px; background: var(--accent); color: #0d1117; border: 0; border-radius: 6px; padding: 6px 12px; font-weight: 600; cursor: pointer; }
  ul { margin: 0; padding-left: 18px; }
  li { margin-bottom: 6px; }
</style>
</head>
<body>
<header>
  <h1>Sigaba Board <span id="repo" class="meta"></span></h1>
  <div class="meta">HEAD <code id="head">-</code> · Updated <span id="updated">-</span> · auto-refresh 5s</div>
</header>
<main>
  <section class="card wide">
    <h2>Live Policy (shared with loop &amp; chat UI) <span id="policy-status" class="meta"></span></h2>
    <textarea id="policy-box" placeholder="Steering instructions for Design &amp; Cryptanalysis workers..."></textarea>
    <button id="save-policy">Save policy.md</button>
  </section>
  <section class="card">
    <h2>Primitives &amp; Best Valid Cost (Design AI)</h2>
    <div id="primitives"></div>
  </section>
  <section class="card">
    <h2>Assumptions &amp; Effective Strength (Cryptanalysis AI)</h2>
    <div id="assumptions"></div>
  </section>
  <section class="card">
    <h2>Open / Stacked PRs</h2>
    <div id="prs"></div>
  </section>
  <section class="card">
    <h2>Active Workers</h2>
    <div id="workers"></div>
  </section>
  <section class="card">
    <h2>Dedicated Orchestrator</h2>
    <div id="orchestrator"></div>
  </section>
  <section class="card wide">
    <h2>Recent Notes (dag/Notes/)</h2>
    <div id="notes"></div>
  </section>
</main>
<script>
const esc = s => String(s ?? '').replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
let policyDirty = false;
const pbox = document.getElementById('policy-box');
pbox.addEventListener('input', () => { policyDirty = true; });
document.getElementById('save-policy').addEventListener('click', async () => {
  const r = await fetch('/api/policy', {
    method: 'POST',
    headers: {'Content-Type': 'text/plain', 'X-Sigaba-Token': '__CSRF_TOKEN__'},
    body: pbox.value
  });
  document.getElementById('policy-status').textContent = r.ok ? 'Saved' : 'Save failed';
  policyDirty = false;
});
async function refresh() {
  const b = await (await fetch('/api/board.json')).json();
  document.getElementById('repo').textContent = b.repo || 'local';
  document.getElementById('head').textContent = b.head || '-';
  document.getElementById('updated').textContent = b.generated_at || '-';
  if (!policyDirty) pbox.value = b.policy || '';

  document.getElementById('primitives').innerHTML = b.primitives.length ? b.primitives.map(p => `
    <div style="margin-bottom:12px">
      <div><strong>${esc(p.primitive_id)}</strong> — Best valid N*: <span class="badge ok">${p.best_cost ?? '∞'}</span> <code>${esc(p.best_submission || 'none')}</code></div>
      <table><thead><tr><th>Submission</th><th>N</th><th>Status</th></tr></thead><tbody>
        ${p.submissions.map(s => `<tr><td><code>${esc(s.prop)}</code></td><td>${esc(s.N)}</td><td>
          <span class="badge ${s.valid_now ? (s.status==='Proved'?'ok':'warn') : 'bad'}">${esc(s.valid_now ? s.status : 'INVALIDATED')}</span>
        </td></tr>`).join('')}
      </tbody></table>
      ${p.open_leaves.length ? `<div class="meta" style="margin-top:6px">Open leaves: ${p.open_leaves.map(l => `<code>${esc(l)}</code>`).join(' ')}</div>` : ''}
    </div>`).join('') : '<div class="muted">No primitives yet.</div>';

  document.getElementById('assumptions').innerHTML = b.assumptions.length ? `
    <table><thead><tr><th>Assumption</th><th>H₀ → H_eff</th><th>Live Dependents</th></tr></thead><tbody>
      ${b.assumptions.map(a => `<tr>
        <td><code>${esc(a.assumption_id)}</code> <span class="muted">(${esc(a.p_id)})</span></td>
        <td>${esc(a.initial_bits)} → <span class="badge ${a.effective_bits < a.initial_bits ? 'bad' : 'ok'}">${esc(a.effective_bits)}</span></td>
        <td>${a.used_by.map(u => `<code>${esc(u.submission)}</code> (k=${esc(u.required_k)})`).join('<br>') || '<span class="muted">none</span>'}</td>
      </tr>`).join('')}
    </tbody></table>` : '<div class="muted">No assumptions yet.</div>';

  document.getElementById('prs').innerHTML = b.open_prs.length ? `<ul>${b.open_prs.map(pr => `
    <li><strong>#${pr.number}</strong> <span class="badge ${pr.ci==='passing'?'ok':pr.ci==='failed'?'bad':'warn'}">${esc(pr.ci)}</span>
    ${pr.draft ? '<span class="badge warn">Draft</span>' : ''}
    ${pr.base && pr.base !== 'main' ? `<span class="badge warn">stacked on ${esc(pr.base)}</span>` : ''}
    ${esc(pr.title)} <span class="muted">(${esc(pr.branch)})</span></li>`).join('')}</ul>` : '<div class="muted">No open PRs.</div>';

  document.getElementById('workers').innerHTML = b.workers.length ? `<ul>${b.workers.map(w => `
    <li><strong>${esc(w.slot)}</strong> <span class="badge ok">${esc(w.role)}</span> <span class="muted">iter ${esc(w.iteration)} · ${esc(w.status)}</span><br/>
    <span class="muted">${esc(w.last_note || '')}</span></li>`).join('')}</ul>` : '<div class="muted">No active workers.</div>';

  const o = b.orchestrator;
  document.getElementById('orchestrator').innerHTML = o ? `
    <div><span class="badge ${o.status==='running'?'ok':o.status==='paused'?'warn':'bad'}">${esc(o.status)}</span>
    <code>${esc(o.provider || '?')}</code> · PID ${esc(o.pid ?? '-')} · iter ${esc(o.iteration ?? 0)} · no-delta ${esc(o.consecutive_no_delta ?? 0)}</div>
    <div class="meta" style="margin-top:6px">Heartbeat: ${esc(o.heartbeat_at || '-')}</div>
    ${o.goal ? `<div class="meta" style="margin-top:4px">Goal: ${esc(o.goal)}</div>` : ''}
    ${o.last_error ? `<div class="meta" style="margin-top:4px;color:var(--bad)">Error: ${esc(o.last_error)}</div>` : ''}
    ${o.last_summary ? `<p style="margin:8px 0 0">${esc(o.last_summary)}</p>` : ''}
  ` : '<div class="muted">Orchestrator not started.</div>';

  document.getElementById('notes').innerHTML = b.notes.length ? `<ul>${b.notes.map(n => `
    <li><code>${esc(n.file)}</code> — <strong>${esc(n.title)}</strong>: <span class="muted">${esc(n.excerpt)}</span></li>`).join('')}</ul>` : '<div class="muted">No notes yet.</div>';
}
refresh();
setInterval(refresh, 5000);
</script>
</body>
</html>
"""


def serve_ui(
    dag_dir: Path | None,
    records_dir: Path | None,
    repo: str | None,
    state_dir: Path,
    include_gh: bool,
    demo: bool,
    host: str,
    port: int,
) -> None:
    """Serve the local human-facing live Web UI on http://<host>:<port>."""
    state_dir.mkdir(parents=True, exist_ok=True)
    policy_path = state_dir / "policy.md"
    csrf_token = secrets.token_hex(16)
    page_html = DASHBOARD_HTML.replace("__CSRF_TOKEN__", csrf_token).encode()
    allowed_hosts = {f"{host}:{port}", f"127.0.0.1:{port}", f"localhost:{port}"}
    allowed_origins = {f"http://{h}" for h in allowed_hosts}

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt: str, *args: Any) -> None:
            pass

        def _send(self, code: int, ctype: str, body: bytes) -> None:
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def _valid_host(self) -> bool:
            req_host = (self.headers.get("Host") or "").strip().lower()
            return req_host in allowed_hosts

        def do_GET(self) -> None:
            if not self._valid_host():
                self._send(403, "text/plain; charset=utf-8", b"forbidden host")
                return
            if self.path in ("/", "/index.html"):
                self._send(200, "text/html; charset=utf-8", page_html)
            elif self.path == "/api/board.json":
                data = (
                    demo_board(state_dir)
                    if demo
                    else compute_board(dag_dir, records_dir, repo, state_dir, include_gh)
                )
                self._send(200, "application/json; charset=utf-8", json.dumps(data, indent=2).encode())
            elif self.path == "/api/policy":
                text = policy_path.read_text() if policy_path.exists() else ""
                self._send(200, "text/plain; charset=utf-8", text.encode())
            else:
                self._send(404, "text/plain; charset=utf-8", b"not found")

        def do_POST(self) -> None:
            if not self._valid_host():
                self._send(403, "text/plain; charset=utf-8", b"forbidden host")
                return
            origin = (self.headers.get("Origin") or "").strip().lower()
            token = (self.headers.get("X-Sigaba-Token") or "").strip()
            if (origin and origin not in allowed_origins) or token != csrf_token:
                self._send(403, "text/plain; charset=utf-8", b"forbidden origin or missing CSRF token")
                return
            if self.path == "/api/policy":
                length = int(self.headers.get("Content-Length", "0"))
                body = self.rfile.read(min(length, 64 * 1024)).decode("utf-8", errors="replace")
                policy_path.write_text(body)
                self._send(200, "application/json; charset=utf-8", b'{"ok":true}')
            else:
                self._send(404, "text/plain; charset=utf-8", b"not found")

    srv = http.server.ThreadingHTTPServer((host, port), Handler)
    print(f"Sigaba Board UI listening on http://{host}:{port} (Ctrl-C to stop)", flush=True)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Deterministic research board and local Web UI.")
    ap.add_argument("--dag", type=Path, default=None, help="Path to DAG repository checkout")
    ap.add_argument("--records", type=Path, default=None, help="Path to records directory")
    ap.add_argument("--repo", default=None, help="GitHub OWNER/REPO for open PR status")
    ap.add_argument("--state-dir", type=Path, default=None, help="Local state directory (default: per-DAG under ~/.sigaba/unhobbled/dags/)")
    ap.add_argument("--no-gh", action="store_true", help="Do not query GitHub CLI for open PRs")
    ap.add_argument("--json", action="store_true", dest="as_json", help="Print canonical board JSON")
    ap.add_argument("--serve", action="store_true", help="Serve local live Web UI")
    ap.add_argument("--host", default="127.0.0.1")
    ap.add_argument("--port", type=int, default=8787)
    ap.add_argument("--demo", action="store_true", help="Use synthetic demo data")
    args = ap.parse_args(argv)
    state_dir = resolve_state_dir(args.dag, args.state_dir)

    if args.serve:
        serve_ui(
            args.dag,
            args.records,
            args.repo,
            state_dir,
            not args.no_gh,
            args.demo,
            args.host,
            args.port,
        )
        return 0

    data = (
        demo_board(state_dir)
        if args.demo
        else compute_board(args.dag, args.records, args.repo, state_dir, not args.no_gh)
    )
    if args.as_json:
        print(json.dumps(data, indent=2, ensure_ascii=False))
    else:
        print(render_markdown(data), end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
