"""v2 provider hooks (docs/RESEARCH_PROTOCOL_V2.md, section 8): enforces H1 (spawn), H2 (prompt
injection), H3 (worker binding), H4 (worker scope & deadline), H5 (orchestrator follow-ups & Git/gh
guards), and H6 (auto-`done` on worker stop) for Claude Code, Codex, and Antigravity.

Always exits 0 and fails closed with an explicit deny on internal errors (Antigravity treats a
crashed hook as allow)."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

from . import providers as P

SPAWN_TOOLS = {
    "claude": "Agent",
    "codex": "collaborationspawn_agent",
    "antigravity": "invoke_subagent",
}
FOLLOWUP_TOOLS = {
    "SendMessage",
    "collaborationfollowup_task",
    "send_message",
    "send_input",
}
WRITE_TOOLS = {"Write", "Edit", "MultiEdit", "write_file", "edit_file", "apply_patch"}
SHELL_TOOLS = {"Bash", "run_command", "shell", "exec_command"}

WORKER_FORBIDDEN_CMD = re.compile(
    r"\b(git\s+(commit|push|checkout|reset|rebase|merge|branch|tag)|"
    r"gh\s+|"
    r"sigaba\s+(?!worker-verify\b)|"
    r"sigaba_research\.py\s+(?!.*worker-verify\b))"
)
ORCH_FORBIDDEN_CMD = re.compile(
    r"(git\s+push\b.*research/|"
    r"gh\s+pr\s+(create|ready|merge|edit)\b|"
    r"\.sigaba/state\b)"
)


def _detect_provider(payload: dict) -> str:
    if "conversationId" in payload or "rootConversationId" in payload or payload.get("tool") in ("invoke_subagent", "send_message"):
        return "antigravity"
    tn = payload.get("tool_name") or ""
    if tn.startswith("collaboration") or "CODEX" in str(payload.get("source", "")):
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


def _path_within(path_str: str, allowed_roots: list[Path]) -> bool:
    try:
        p = Path(path_str).expanduser().resolve()
    except OSError:
        return False
    return any(p == r or r in p.parents for r in allowed_roots)


def handle_event(ctl, event: str, payload: dict) -> dict:
    """Handle one hook event (`PreToolUse`, `SubagentStart`, `SubagentStop`, `Stop`). Fails closed."""
    provider = _detect_provider(payload)
    try:
        return _handle_inner(ctl, provider, event, payload)
    except Exception as e:
        return _deny(provider, f"sigaba hook internal error (fail-closed): {e}")


def _handle_inner(ctl, provider: str, event: str, payload: dict) -> dict:
    # Do nothing in sessions that have never run `sigaba next` (no live/pending dispatches).
    live = ctl.st.dispatches("state IN ('pending','spawning','running','reported')")
    if not live:
        return _allow(provider)

    session_id = str(payload.get("session_id") or payload.get("rootConversationId") or "default")
    worker_id = payload.get("agent_id")
    if provider == "antigravity":
        conv = payload.get("conversationId")
        root = payload.get("rootConversationId")
        if conv and root and conv != root:
            worker_id = conv

    # H3: Bind worker on SubagentStart (Claude Code & Codex).
    if event == "SubagentStart":
        spawning = ctl.st.dispatches("state='spawning'")
        if not spawning or not worker_id:
            return {}
        d = spawning[0]
        ctl.st.update_dispatch(d["dispatch_id"], worker_id=str(worker_id), state="running")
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
        ctl.done(d["task_id"], transcript_path=Path(tp) if tp else None)
        return {}

    if event != "PreToolUse":
        return _allow(provider)

    tool = _tool_name(payload)
    args = _tool_input(payload)

    # Antigravity H3 lazy bind: first tool call from a new subagent conversationId binds it.
    if provider == "antigravity" and worker_id:
        if ctl.st.dispatch_by_worker(str(worker_id)) is None:
            spawning = ctl.st.dispatches("state='spawning'")
            if spawning:
                ctl.st.update_dispatch(spawning[0]["dispatch_id"], worker_id=str(worker_id), state="running")

    # H4: Bound worker scope, deadline, grace, and post-report cutoff.
    if worker_id:
        d = ctl.st.dispatch_by_worker(str(worker_id))
        if d is not None:
            now = ctl.clock()
            t = ctl.st.task(d["task_id"])
            wt = Path(t["worktree"]).resolve()
            scratch = ctl.path("scratch", t["task_id"]).resolve()
            report_path = (wt / P.INBOX / "report.json").resolve()
            if d["state"] == "expired" or now > float(d["grace_until"]):
                return _deny(provider, "dispatch expired; stop now")
            if d["state"] == "reported" or report_path.exists():
                ctl.st.update_dispatch(d["dispatch_id"], state="reported")
                return _deny(provider, "report already written; stop now")
            if now > float(d["deadline"]):
                # Grace period: allow ONLY writing report.json.
                target_path = args.get("file_path") or args.get("Path") or args.get("path") or ""
                if tool in WRITE_TOOLS and target_path and Path(target_path).expanduser().resolve() == report_path:
                    return _allow(provider)
                return _deny(provider, f"deadline reached; only writing {report_path} is allowed")
            if tool in WRITE_TOOLS:
                target_path = args.get("file_path") or args.get("Path") or args.get("path") or ""
                if not target_path or not _path_within(target_path, [wt, scratch]):
                    return _deny(provider, f"worker may only write inside {wt} or {scratch}")
            if tool in SHELL_TOOLS:
                cmd = str(args.get("command") or args.get("CommandLine") or args.get("cmd") or "")
                if WORKER_FORBIDDEN_CMD.search(cmd) or ".sigaba/state" in cmd:
                    return _deny(provider, "worker may not run git writes, gh, or controller commands other than worker-verify")
            return _allow(provider)

    # H1 & H2: Orchestrator subagent spawn validation & canonical prompt injection.
    if tool in SPAWN_TOOLS.values():
        if provider == "claude":
            role = str(args.get("subagent_type") or "")
            did = str(args.get("description") or "").strip()
        elif provider == "codex":
            role = str(args.get("agent_type") or "")
            did = str(args.get("task_name") or "").strip()
        else:
            role = "sigaba-worker"
            did = str(args.get("Role") or "").strip()
        if role == "sigaba-worker":
            if ctl.st.dispatches("state='spawning' AND session_id=?", session_id):
                return _deny(provider, "another worker spawn is already pending in this session")
            d = ctl.st.dispatch(did)
            if d is None or d["state"] != "pending":
                return _deny(provider, f"H1: `{did}` is not a live unused dispatch ID from `sigaba next`")
            ctl.st.update_dispatch(did, state="spawning", session_id=session_id)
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
    if tool in FOLLOWUP_TOOLS:
        target_id = str(args.get("to") or args.get("target") or args.get("Recipient") or "")
        if target_id and ctl.st.dispatch_by_worker(target_id) is not None:
            return _deny(provider, "H5: follow-up messages to research workers are not allowed")
        if any(d["state"] in ("spawning", "running") for d in live):
            return _deny(provider, "H5: follow-up messages to research workers are not allowed")
    if tool in SHELL_TOOLS:
        cmd = str(args.get("command") or args.get("CommandLine") or args.get("cmd") or "")
        if ORCH_FORBIDDEN_CMD.search(cmd):
            return _deny(provider, "H5: publish research via `sigaba` commands, not direct git push/gh pr/state edits")
    return _allow(provider)


def install_hooks(ctl, provider: str | None = None) -> dict:
    """Install user-level hooks for detected (or requested) providers."""
    cmd_base = f"{sys.executable} {P.CORE / 'python' / 'sigaba_research.py'} --home {ctl.home} --repo {ctl.repo} hook"
    installed: dict[str, str] = {}
    notes: list[str] = []
    targets = [provider] if provider else list(P.PROVIDERS)
    home = Path.home()

    if "claude" in targets and (home / ".claude").exists():
        cfg_path = home / ".claude" / "settings.json"
        cfg = json.loads(cfg_path.read_text()) if cfg_path.exists() else {}
        hooks = cfg.setdefault("hooks", {})
        for ev in ("PreToolUse", "SubagentStart", "SubagentStop"):
            entry = {"matcher": "*", "hooks": [{"type": "command", "command": f"{cmd_base} {ev}"}]}
            lst = [h for h in hooks.get(ev, []) if "sigaba_research.py" not in json.dumps(h)]
            lst.append(entry)
            hooks[ev] = lst
        cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
        installed["claude"] = str(cfg_path)

    if "codex" in targets and (home / ".codex").exists():
        cfg_path = home / ".codex" / "hooks.json"
        cfg = json.loads(cfg_path.read_text()) if cfg_path.exists() else {}
        hooks = cfg.setdefault("hooks", {})
        for ev in ("PreToolUse", "SubagentStart", "SubagentStop"):
            entry = {"matcher": "*", "hooks": [{"type": "command", "command": f"{cmd_base} {ev}"}]}
            lst = [h for h in hooks.get(ev, []) if "sigaba_research.py" not in json.dumps(h)]
            lst.append(entry)
            hooks[ev] = lst
        cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
        installed["codex"] = str(cfg_path)
        notes.append("Codex requires one-time approval via `/hooks` per CODEX_HOME.")

    if "antigravity" in targets and (home / ".gemini" / "config").exists():
        cfg_path = home / ".gemini" / "config" / "hooks.json"
        cfg = json.loads(cfg_path.read_text()) if cfg_path.exists() else {}
        hooks = cfg.setdefault("hooks", {})
        for ev in ("PreToolUse", "Stop"):
            entry = {"matcher": "*", "hooks": [{"type": "command", "command": f"{cmd_base} {ev}"}]}
            lst = [h for h in hooks.get(ev, []) if "sigaba_research.py" not in json.dumps(h)]
            lst.append(entry)
            hooks[ev] = lst
        cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
        installed["antigravity"] = str(cfg_path)

    return {"installed": installed, "notes": notes}
