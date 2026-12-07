"""Provider hooks (docs/RESEARCH_PROTOCOL.md, section 8): enforces H1 (spawn), H2 (prompt
injection), H3 (atomic session/provider worker binding), H4 (worker scope, apply_patch multi-path
confinement, shell write confinement & deadline/grace), H5 (orchestrator follow-ups & Git/gh
guards), and H6 (auto-`done` on worker stop) for Claude Code, Codex, and Antigravity.

Always exits 0 and fails closed with an explicit deny on internal errors (Antigravity treats a
crashed hook as allow)."""

from __future__ import annotations

import json
import os
import re
import shlex
import sys
from pathlib import Path

from . import providers as P

SPAWN_TOOLS = {
    "claude": "Agent",
    "codex": "spawn_agent",
    "antigravity": "invoke_subagent",
}
SPAWN_TOOL_NAMES = {"Agent", "spawn_agent", "collaborationspawn_agent", "invoke_subagent"}
FOLLOWUP_TOOLS = {
    "SendMessage",
    "collaborationfollowup_task",
    "send_message",
    "send_input",
}
WRITE_TOOLS = {"Write", "Edit", "MultiEdit", "write_file", "edit_file", "apply_patch"}
SHELL_TOOLS = {"Bash", "run_command", "shell", "exec_command"}

WORKER_FORBIDDEN_CMD = re.compile(
    r"\b(git\s+(commit|push|checkout|reset|rebase|merge|branch|tag)|gh\s+)"
)
SIGABA_CMD_RE = re.compile(r"(?:^|[;&|(\s])(?:\S*/)?(?:sigaba|sigaba_research\.py)(?=\s|$)")
_CMD_RUNNERS = {"env", "exec", "command", "nice", "nohup", "time", "timeout"}
_SHELL_BINS = {"sh", "bash", "zsh", "dash", "ksh", "fish"}
ORCH_FORBIDDEN_CMD = re.compile(
    r"(git\s+push\b.*research/|"
    r"gh\s+pr\s+(create|ready|merge|edit)\b|"
    r"\.sigaba/state\b)"
)
PATCH_PATH_RE = re.compile(
    r"^(?:\*\*\*\s+(?:Update|Add|Delete)\s+File:\s+|\*\*\*\s+Move\s+to:\s+|\+\+\+\s+(?:b/)?)(.+)$",
    re.M,
)
SHELL_WRITE_RE = re.compile(r"(?:>>?|\b(?:tee|cp|mv|rm|touch|mkdir|chmod|ln|dd)\b|sed\s+-i)")
ABS_PATH_RE = re.compile(r"(?:^|[\s'\"=>:])(/(?:[^\s'\"<>|;&)]+))")


def _has_forbidden_sigaba_cmd(cmd: str) -> bool:
    """Return True if cmd invokes sigaba/sigaba_research.py with any subcommand other than worker-verify."""
    for seg in re.split(r"[;&|\n()`]+", cmd):
        seg = seg.strip()
        if not seg:
            continue
        try:
            toks = shlex.split(seg)
        except ValueError:
            toks = seg.split()
        if not toks:
            continue
        head = os.path.basename(toks[0])
        if head in _SHELL_BINS or head in _CMD_RUNNERS:
            in_shell = head in _SHELL_BINS
            for k, tok in enumerate(toks):
                if not in_shell and os.path.basename(tok) in _SHELL_BINS:
                    in_shell = True
                    continue
                if in_shell and tok.startswith("-") and "c" in tok[1:] and k + 1 < len(toks):
                    if _has_forbidden_sigaba_cmd(toks[k + 1]):
                        return True
                    break
        can_invoke = (
            head in ("sigaba", "sigaba_research.py")
            or head.startswith("python")
            or head in _CMD_RUNNERS
            or "=" in toks[0]
        )
        if not can_invoke:
            continue
        for idx, tok in enumerate(toks):
            if os.path.basename(tok) in ("sigaba", "sigaba_research.py"):
                subcmd = None
                j = idx + 1
                while j < len(toks):
                    arg = toks[j]
                    if arg in ("--home", "--repo"):
                        j += 2
                        continue
                    if arg.startswith("-"):
                        j += 1
                        continue
                    subcmd = arg
                    break
                if subcmd != "worker-verify":
                    return True
                break
    return False


def _detect_provider(payload: dict) -> str:
    if "conversationId" in payload or "rootConversationId" in payload or payload.get("tool") in ("invoke_subagent", "send_message"):
        return "antigravity"
    tn = payload.get("tool_name") or ""
    if (tn.startswith("collaboration") or tn in ("spawn_agent", "send_input")
            or "CODEX" in str(payload.get("source", "")) or os.environ.get("CODEX_THREAD_ID")):
        return "codex"
    return "claude"


def _deny(provider: str, reason: str) -> dict:
    if provider == "antigravity":
        return {"decision": "deny", "reason": reason}
    return {
        "hookSpecificOutput": {
            "hookEventName": "PreToolUse",
            "permissionDecision": "deny",
            "permissionDecisionReason": reason,
        }
    }


def _allow(provider: str, extra: dict | None = None) -> dict:
    if extra:
        return extra
    if provider == "antigravity":
        return {"decision": "allow"}
    return {}


def _tool_name(payload: dict) -> str:
    return str(payload.get("tool_name") or payload.get("tool") or "")


def _tool_input(payload: dict) -> dict:
    ti = payload.get("tool_input") or payload.get("args") or {}
    return ti if isinstance(ti, dict) else {}


def _resolve_path(path_str: str, base_dir: Path) -> Path | None:
    try:
        p = Path(path_str).expanduser()
        if not p.is_absolute():
            p = base_dir / p
        return p.resolve()
    except OSError:
        return None


def _path_within(path: Path | None, allowed_roots: list[Path]) -> bool:
    if path is None:
        return False
    return any(path == r or r in path.parents for r in allowed_roots)


def _extract_write_paths(tool: str, args: dict, base_dir: Path) -> list[Path | None]:
    if tool == "apply_patch":
        patch = str(args.get("patch") or args.get("input") or args.get("diff") or "")
        found = [m.group(1).strip() for m in PATCH_PATH_RE.finditer(patch)]
        if not found:
            return [None]
        return [_resolve_path(f, base_dir) for f in found if f != "/dev/null"]
    target_path = args.get("file_path") or args.get("Path") or args.get("path") or ""
    if not target_path:
        return [None]
    return [_resolve_path(str(target_path), base_dir)]


def _reserve_spawn(ctl, did: str, provider: str, session_id: str) -> tuple[dict | None, str | None]:
    """Atomically reserve `did` as `spawning` for `(provider, session_id)` if no other spawn is
    pending in the same session and `did` is still `pending`."""
    with ctl.st.transaction():
        existing = ctl.st.one(
            "SELECT dispatch_id FROM dispatches WHERE state='spawning' AND provider=? AND session_id=? LIMIT 1",
            provider, session_id,
        )
        if existing is not None:
            return None, "another worker spawn is already pending in this session"
        now = ctl.clock()
        cur = ctl.st.x(
            "UPDATE dispatches SET state='spawning', provider=?, session_id=? "
            "WHERE dispatch_id=? AND state='pending' AND deadline > ?",
            provider, session_id, did, now,
        )
        if cur.rowcount != 1:
            return None, f"H1: `{did}` is not a live unused dispatch ID from `sigaba next`"
        return ctl.st.dispatch(did), None


def _claim_spawning(ctl, provider: str, session_id: str, worker_id: str) -> dict | None:
    """Atomically bind `worker_id` to the pending `spawning` dispatch for `(provider, session_id)`."""
    with ctl.st.transaction():
        row = ctl.st.one(
            "SELECT * FROM dispatches WHERE state='spawning' AND provider=? AND session_id=? "
            "ORDER BY created ASC LIMIT 1",
            provider, session_id,
        )
        if row is None:
            return None
        cur = ctl.st.x(
            "UPDATE dispatches SET worker_id=?, state='running' WHERE dispatch_id=? AND state='spawning'",
            worker_id, row["dispatch_id"],
        )
        if cur.rowcount != 1:
            return None
        return ctl.st.dispatch(row["dispatch_id"])


def handle_event(ctl, event: str, payload: dict) -> dict:
    """Handle one hook event (`PreToolUse`, `SubagentStart`, `SubagentStop`, `Stop`). Fails closed
    on `PreToolUse`, and logs errors to stderr without emitting a `PreToolUse` payload on stop events."""
    provider = _detect_provider(payload)
    try:
        return _handle_inner(ctl, provider, event, payload)
    except Exception as e:
        if event in ("SubagentStop", "Stop", "SubagentStart"):
            print(f"sigaba hook error ({event}): {e}", file=sys.stderr)
            return {}
        return _deny(provider, f"sigaba hook internal error (fail-closed): {e}")


def _handle_inner(ctl, provider: str, event: str, payload: dict) -> dict:
    # Keep hooks active for all non-done dispatches including `expired` until worker stops.
    live = ctl.st.dispatches("state IN ('pending','spawning','running','reported','expired')")
    if not live:
        return _allow(provider)

    session_id = str(payload.get("session_id") or payload.get("rootConversationId") or "default")
    worker_id = payload.get("agent_id")
    if provider == "antigravity":
        conv = payload.get("conversationId")
        root = payload.get("rootConversationId")
        if conv and root and conv != root:
            worker_id = conv

    # H3: Atomically bind worker on SubagentStart (Claude Code & Codex) scoped by provider + session.
    if event == "SubagentStart":
        if not worker_id:
            return {}
        agent_type = str(payload.get("agent_type") or payload.get("subagent_type") or "").strip()
        if agent_type and agent_type != "sigaba-worker":
            return {}
        d = _claim_spawning(ctl, provider, session_id, str(worker_id))
        if d is None:
            return {}
        if provider == "codex" and d.get("prompt_file") and Path(d["prompt_file"]).is_file():
            return {
                "hookSpecificOutput": {
                    "hookEventName": "SubagentStart",
                    "additionalContext": Path(d["prompt_file"]).read_text(),
                }
            }
        return {}

    # H6: Run `sigaba done` when a bound worker stops.
    if event in ("SubagentStop", "Stop"):
        if not worker_id:
            return {}
        d = ctl.st.dispatch_by_worker(str(worker_id))
        if d is None:
            return {}
        tp = payload.get("agent_transcript_path") or payload.get("transcript_path")
        t = ctl.st.task(d["task_id"])
        # A late stop from a superseded dispatch must NEVER touch a replacement dispatch;
        # an explicit stop or invalidation expiration followed by a grace-period report on the
        # same dispatch IS ingested (keeping cancelled tasks cancelled).
        has_newer = bool(ctl.st.all(
            "SELECT dispatch_id FROM dispatches WHERE task_id=? AND dispatch_id!=? AND created>=?",
            d["task_id"], d["dispatch_id"], d["created"],
        ))
        has_grace_report = bool(
            t and t["state"] == "cancelled" and d["state"] in ("expired", "reported")
            and t.get("worktree") and (Path(t["worktree"]) / P.INBOX / "report.json").exists()
        )
        if t and not has_newer and (t["state"] == "running" or has_grace_report):
            target_ctl = ctl.for_repo(t["repo"]) if t["repo"] != ctl.repo else ctl
            target_ctl.done(
                d["task_id"],
                transcript_path=Path(tp) if tp else None,
                dispatch_id=d["dispatch_id"],
                preserve_cancelled=has_grace_report,
            )
        else:
            ctl.st.update_dispatch(d["dispatch_id"], state="done", ended=ctl.clock())
        return {}

    if event != "PreToolUse":
        return _allow(provider)

    tool = _tool_name(payload)
    args = _tool_input(payload)

    # Antigravity H3 lazy bind: first tool call from a new subagent conversationId claims its dispatch,
    # unless the payload identifies a non-worker agent role/type.
    if provider == "antigravity" and worker_id:
        if ctl.st.dispatch_by_worker(str(worker_id)) is None:
            ag_type = str(payload.get("agent_type") or payload.get("TypeName") or "").strip()
            ag_role = str(payload.get("role") or payload.get("Role") or "").strip()
            if (not ag_type or ag_type in ("self", "sigaba-worker")) and (
                not ag_role or ag_role == "sigaba-worker" or re.fullmatch(r"d_[0-9a-f]{16}", ag_role)
            ):
                _claim_spawning(ctl, provider, session_id, str(worker_id))

    # H4: Bound worker scope, deadline, grace, expiration, and post-report cutoff.
    if worker_id:
        d = ctl.st.dispatch_by_worker(str(worker_id))
        if d is not None:
            now = ctl.clock()
            t = ctl.st.task(d["task_id"])
            wt = Path(t["worktree"]).resolve()
            scratch = ctl.path("scratch", t["task_id"]).resolve()
            report_path = (wt / P.INBOX / "report.json").resolve()
            if now > float(d["grace_until"]):
                return _deny(provider, "dispatch grace window ended; stop now")
            if d["state"] == "reported" or report_path.exists():
                ctl.st.update_dispatch(d["dispatch_id"], state="reported")
                return _deny(provider, "report already written; stop now")
            # Expired (in-flight invalidation/stop) OR past deadline -> report-only grace window.
            if d["state"] == "expired" or now > float(d["deadline"]):
                if tool in WRITE_TOOLS:
                    paths = _extract_write_paths(tool, args, wt)
                    if paths and all(p == report_path for p in paths):
                        return _allow(provider)
                return _deny(provider, f"deadline/expiration reached; only writing {report_path} is allowed")
            if tool in WRITE_TOOLS:
                paths = _extract_write_paths(tool, args, wt)
                if not paths or not all(_path_within(p, [wt, scratch]) for p in paths):
                    return _deny(provider, f"worker may only write inside {wt} or {scratch}")
            if tool in SHELL_TOOLS:
                cmd = str(args.get("command") or args.get("CommandLine") or args.get("cmd") or "")
                if WORKER_FORBIDDEN_CMD.search(cmd) or _has_forbidden_sigaba_cmd(cmd) or ".sigaba/state" in cmd:
                    return _deny(provider, "worker may not run git writes, gh, or controller commands other than worker-verify")
                cwd_arg = args.get("cwd") or args.get("workdir")
                if cwd_arg and not _path_within(_resolve_path(str(cwd_arg), wt), [wt, scratch]):
                    return _deny(provider, f"worker shell cwd must be inside {wt} or {scratch}")
                if SHELL_WRITE_RE.search(cmd):
                    for m in ABS_PATH_RE.finditer(cmd):
                        p = _resolve_path(m.group(1), wt)
                        if p is not None and str(p) != "/dev/null" and not _path_within(p, [wt, scratch]):
                            return _deny(provider, f"worker shell write outside {wt} or {scratch}: {p}")
            return _allow(provider)

    # H1 & H2: Orchestrator subagent spawn validation & canonical prompt injection.
    if tool in SPAWN_TOOL_NAMES:
        if provider == "claude":
            role = str(args.get("subagent_type") or "")
            did = str(args.get("description") or "").strip()
        elif provider == "codex":
            role = str(args.get("agent_type") or "")
            did = str(args.get("task_name") or "").strip()
        else:
            did = str(args.get("Role") or "").strip()
            has_ag_session = any(
                d.get("provider") == "antigravity" and d.get("session_id") == session_id
                for d in live
            )
            has_ag_live = any(d.get("provider") == "antigravity" for d in live)
            is_ag_worker = (
                str(args.get("TypeName") or "") == "sigaba-worker"
                or bool(re.fullmatch(r"d_[0-9a-f]{16}", did))
                or (has_ag_live and has_ag_session)
            )
            role = "sigaba-worker" if is_ag_worker else ""
        if role == "sigaba-worker":
            d, err = _reserve_spawn(ctl, did, provider, session_id)
            if err is not None or d is None:
                return _deny(provider, err or f"H1: `{did}` is not a live unused dispatch ID from `sigaba next`")
            prompt_text = Path(d["prompt_file"]).read_text() if d.get("prompt_file") and Path(d["prompt_file"]).is_file() else ""
            if provider == "claude" and prompt_text:
                return {
                    "hookSpecificOutput": {
                        "hookEventName": "PreToolUse",
                        "permissionDecision": "allow",
                        "updatedInput": {**args, "prompt": prompt_text},
                    }
                }
            if provider == "antigravity" and prompt_text:
                return {"decision": "allow", "overwrite": {"Prompt": prompt_text}}
            return _allow(provider)
        return _allow(provider)

    # H5: Orchestrator follow-ups to bound workers & direct Git/gh/state mutations.
    # Scoped strictly to sessions that have active research dispatches (never interfere with
    # unrelated sessions that have not run `sigaba next` / spawned a research worker).
    session_live = [
        d for d in live
        if d.get("provider") == provider and d.get("session_id") == session_id
        and d["state"] in ("spawning", "running", "reported", "expired")
    ]
    if tool in FOLLOWUP_TOOLS:
        target_id = str(args.get("to") or args.get("target") or args.get("Recipient") or "")
        if target_id and ctl.st.dispatch_by_worker(target_id) is not None:
            return _deny(provider, "H5: follow-up messages to research workers are not allowed")
        if not target_id and session_live:
            return _deny(provider, "H5: follow-up messages to research workers are not allowed")
    if tool in WRITE_TOOLS and session_live:
        protected = [ctl.home.resolve(), *[p.resolve() for p in hook_config_paths()]]
        paths = _extract_write_paths(tool, args, Path.cwd())
        if any(_path_within(p, protected) for p in paths):
            return _deny(provider, "H5: orchestrator may not edit hook configuration or local controller state")
    if tool in SHELL_TOOLS and session_live:
        cmd = str(args.get("command") or args.get("CommandLine") or args.get("cmd") or "")
        if ORCH_FORBIDDEN_CMD.search(cmd):
            return _deny(provider, "H5: publish research via `sigaba` commands, not direct git push/gh pr/state edits")
    return _allow(provider)


def hook_config_paths() -> list[Path]:
    """Return the provider hook configuration paths using the same resolution as `install_hooks`."""
    home = Path.home()
    codex_dir = Path(os.environ["CODEX_HOME"]).expanduser() if os.environ.get("CODEX_HOME") else (home / ".codex")
    return [
        home / ".claude" / "settings.json",
        codex_dir / "hooks.json",
        home / ".gemini" / "config" / "hooks.json",
    ]


def install_hooks(ctl, provider: str | None = None) -> dict:
    """Install user-level hooks for detected (or requested) providers."""
    cmd_base = (
        f"{shlex.quote(sys.executable)} "
        f"{shlex.quote(str(P.CORE / 'python' / 'sigaba_research.py'))} "
        f"--home {shlex.quote(str(ctl.home))} --repo {shlex.quote(str(ctl.repo))} hook"
    )
    installed: dict[str, str] = {}
    notes: list[str] = []
    targets = [provider] if provider else list(P.PROVIDERS)
    home = Path.home()

    if "claude" in targets and (home / ".claude").exists():
        cfg_path = home / ".claude" / "settings.json"
        cfg = json.loads(cfg_path.read_text()) if cfg_path.exists() else {}
        hooks = cfg.setdefault("hooks", {})
        for ev in ("PreToolUse", "SubagentStart", "SubagentStop"):
            entry = {"matcher": ".*", "hooks": [{"type": "command", "command": f"{cmd_base} {ev}"}]}
            lst = [h for h in hooks.get(ev, []) if "sigaba_research.py" not in json.dumps(h)]
            lst.append(entry)
            hooks[ev] = lst
        cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
        role_src = P.CORE / ".claude" / "agents" / "sigaba-worker.md"
        if role_src.is_file():
            role_dst = home / ".claude" / "agents" / "sigaba-worker.md"
            role_dst.parent.mkdir(parents=True, exist_ok=True)
            role_dst.write_text(role_src.read_text())
        installed["claude"] = str(cfg_path)

    codex_dir = Path(os.environ["CODEX_HOME"]).expanduser() if os.environ.get("CODEX_HOME") else (home / ".codex")
    if "codex" in targets and codex_dir.exists():
        cfg_path = codex_dir / "hooks.json"
        cfg = json.loads(cfg_path.read_text()) if cfg_path.exists() else {}
        hooks = cfg.setdefault("hooks", {})
        for ev in ("PreToolUse", "SubagentStart", "SubagentStop"):
            entry = {"matcher": ".*", "hooks": [{"type": "command", "command": f"{cmd_base} {ev}"}]}
            lst = [h for h in hooks.get(ev, []) if "sigaba_research.py" not in json.dumps(h)]
            lst.append(entry)
            hooks[ev] = lst
        cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
        role_src = P.CORE / ".codex" / "agents" / "sigaba-worker.toml"
        if role_src.is_file():
            role_dst = codex_dir / "agents" / "sigaba-worker.toml"
            role_dst.parent.mkdir(parents=True, exist_ok=True)
            role_dst.write_text(role_src.read_text())
        installed["codex"] = str(cfg_path)
        notes.append("Codex requires one-time approval via `/hooks` per CODEX_HOME.")

    if "antigravity" in targets and (home / ".gemini" / "config").exists():
        cfg_path = home / ".gemini" / "config" / "hooks.json"
        cfg = json.loads(cfg_path.read_text()) if cfg_path.exists() else {}
        hooks = cfg.setdefault("hooks", {})
        for ev in ("PreToolUse", "Stop"):
            entry = {"matcher": ".*", "hooks": [{"type": "command", "command": f"{cmd_base} {ev}"}]}
            lst = [h for h in hooks.get(ev, []) if "sigaba_research.py" not in json.dumps(h)]
            lst.append(entry)
            hooks[ev] = lst
        cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
        installed["antigravity"] = str(cfg_path)

    return {"installed": installed, "notes": notes}
