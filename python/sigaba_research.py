#!/usr/bin/env python3
"""Unified Sigaba-Neo unhobbled CLI (docs/UNHOBBLED_HARNESS.md).

Subcommands:
    board        --dag DIR [--repo O/R] [--json | --serve]
    orchestrator {start,status,logs,steer,pause,resume,rotate,stop,worker-update} ...
    automerge    --repo O/R [--dag DIR] [--interval S] [--once] [--dry-run]
    statement    {submission,attack,refute-premise} ...
    verify       --dag BASE --new NEW --out OUT ...
    doctor       check git, gh, python3, lake, and agent CLI availability
    skills sync  sync .claude/skills/ -> .agents/skills/ and plugin/skills/
"""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

CORE = Path(__file__).resolve().parents[1]


def _doctor() -> int:
    checks = {}
    for tool in ("git", "gh", "python3", "lake"):
        checks[tool] = shutil.which(tool) is not None
    providers = {
        "claude": shutil.which("claude") is not None,
        "codex": shutil.which("codex") is not None,
        "antigravity": shutil.which("agy") is not None,
    }
    gh_user = None
    if checks["gh"]:
        r = subprocess.run(["gh", "api", "user", "--jq", ".login"], capture_output=True, text=True)
        if r.returncode == 0:
            gh_user = r.stdout.strip()
    out = {
        "ok": all(checks.values()),
        "tools": checks,
        "providers": providers,
        "gh_user": gh_user,
        "core": str(CORE),
    }
    print(json.dumps(out, indent=2))
    return 0 if out["ok"] else 1


def _skills_sync() -> int:
    src_root = CORE / ".claude" / "skills"
    targets = [CORE / ".agents" / "skills", CORE / "plugin" / "skills"]
    for dst_root in targets:
        if dst_root.exists():
            shutil.rmtree(dst_root)
        shutil.copytree(src_root, dst_root)
    print(json.dumps({"synced": [str(t.relative_to(CORE)) for t in targets]}))
    return 0


def _legacy_hook_noop(args: list[str]) -> int | None:
    """Handle retired v0.5–v0.6 `[--home DIR] [--repo OWNER/NAME] hook [EVENT]` calls as no-op allow."""
    i = 0
    while i < len(args):
        a = args[i]
        if a in ("--home", "--repo"):
            if i + 1 >= len(args):
                return None
            i += 2
        elif a.startswith("--home=") or a.startswith("--repo="):
            i += 1
        else:
            break
    if i >= len(args) or args[i] != "hook" or len(args) - i > 2:
        return None
    raw = ""
    try:
        if not sys.stdin.isatty():
            raw = sys.stdin.read()
    except OSError:
        raw = ""
    try:
        data = json.loads(raw) if raw.strip() else {}
    except json.JSONDecodeError:
        data = {}
    is_antigravity = isinstance(data, dict) and (
        "conversationId" in data
        or "rootConversationId" in data
        or data.get("tool") in ("invoke_subagent", "send_message")
    )
    print(json.dumps({"decision": "allow"} if is_antigravity else {}))
    return 0


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in ("-h", "--help"):
        print(__doc__)
        return 0

    legacy_rc = _legacy_hook_noop(args)
    if legacy_rc is not None:
        return legacy_rc

    cmd, rest = args[0], args[1:]
    if cmd == "board":
        import sigaba_board
        return sigaba_board.main(rest)
    if cmd == "orchestrator":
        import sigaba_orchestrator
        return sigaba_orchestrator.main(rest)
    if cmd == "automerge":
        import sigaba_automerge
        return sigaba_automerge.main(rest)
    if cmd == "statement":
        import sigaba_statement
        return sigaba_statement.main(rest)
    if cmd == "verify":
        import dag_verify
        return dag_verify.main(["verify", *rest])
    if cmd == "doctor":
        return _doctor()
    if cmd == "skills" and rest == ["sync"]:
        return _skills_sync()

    print(f"unknown command: {cmd!r}\n\n{__doc__}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
