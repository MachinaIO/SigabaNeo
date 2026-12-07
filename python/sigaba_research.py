#!/usr/bin/env python3
"""The research controller v2 CLI (docs/RESEARCH_PROTOCOL_V2.md, section 9). JSON on standard
output. Exit status: 0 success, 2 usage or protocol error, 3 permission, 4 network or provider,
5 verification failure.

    python3 python/sigaba_research.py [--home DIR] [--repo OWNER/NAME] COMMAND ...
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from research import controller as C  # noqa: E402
from research import hooks as H  # noqa: E402
from research.remote import RemoteError  # noqa: E402

CORE = Path(__file__).resolve().parents[1]


def default_repo() -> str | None:
    p = CORE / "DAG_REPO_URL"
    if not p.exists():
        return None
    for line in p.read_text().splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            return line.removeprefix("https://github.com/").removesuffix(".git").strip("/")
    return None


def checkout_repo(cwd: str | None = None) -> str | None:
    def git(*args):
        r = subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True)
        return r.stdout.strip() if r.returncode == 0 else ""
    if not all(subprocess.run(["git", "cat-file", "-e", f"HEAD:{p}"], cwd=cwd,
                              capture_output=True).returncode == 0
               for p in ("dag", "meta/trusted.json")):
        return None
    m = re.match(r"^(?:https://|ssh://git@|git@)github\.com[:/]([\w.-]+/[\w.-]+?)(?:\.git)?/?$",
                 git("remote", "get-url", "origin"))
    rec = git("config", "--get", "sigaba.origin")
    if m and (not rec or m.group(1).lower() == rec):
        return m.group(1)
    return rec if re.fullmatch(r"[\w.-]+/[\w.-]+", rec) else None


def load(path: str):
    return json.loads(Path(path).read_text() if path != "-" else sys.stdin.read())


def parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(prog="sigaba_research.py", description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--home", default=os.environ.get("SIGABA_HOME", "~/.sigaba"))
    ap.add_argument("--repo", default=None)
    sub = ap.add_subparsers(dest="cmd", required=True)

    sub.add_parser("doctor")
    sub.add_parser("sync")
    sub.add_parser("status")

    g = sub.add_parser("goals").add_subparsers(dest="sub", required=True)
    g.add_parser("list")
    x = g.add_parser("show")
    x.add_argument("fingerprint")

    g = sub.add_parser("goal").add_subparsers(dest="sub", required=True)
    x = g.add_parser("prepare")
    x.add_argument("--file", required=True)
    x.add_argument("--dir")
    x.add_argument("--distinct", metavar="REASON")
    x = g.add_parser("review")
    x.add_argument("--dir", required=True)
    x = g.add_parser("register")
    x.add_argument("--dir", required=True)

    x = sub.add_parser("propose")
    x.add_argument("--file", required=True, help="JSON list of task proposals (max 6)")

    x = sub.add_parser("next")
    x.add_argument("--minutes", type=int, default=C.DEFAULT_DISPATCH_MINUTES)
    x.add_argument("--provider", choices=["claude", "codex", "antigravity"], default="claude")

    x = sub.add_parser("done")
    x.add_argument("task")
    x.add_argument("--transcript", type=Path, default=None)

    x = sub.add_parser("resume")
    x.add_argument("task")

    x = sub.add_parser("wait-gate")
    x.add_argument("--timeout", type=int, default=15, help="timeout in minutes")
    x.add_argument("--poll", type=int, default=15, help="poll interval in seconds")

    x = sub.add_parser("pause")
    x.add_argument("--off", action="store_true", help="resume new dispatches")

    x = sub.add_parser("stop")
    x.add_argument("task", nargs="?", default=None)

    x = sub.add_parser("worker-verify")
    x.add_argument("--dir", default=".")

    x = sub.add_parser("pr")
    x.add_argument("action", choices=["fetch"])
    x.add_argument("--task", required=True)
    x.add_argument("--pr", type=int, required=True)

    x = sub.add_parser("hooks")
    x.add_argument("action", choices=["install"])
    x.add_argument("--provider", choices=["claude", "codex", "antigravity"], default=None)

    x = sub.add_parser("hook")
    x.add_argument("event")

    x = sub.add_parser("gc")
    x.add_argument("--dry-run", action="store_true")
    x.add_argument("--retention-days", type=float, default=1.0)

    x = sub.add_parser("skills")
    x.add_argument("action", choices=["sync", "diff"])

    lg = sub.add_parser("learning").add_subparsers(dest="sub", required=True)
    lg.add_parser("doctor")
    x = lg.add_parser("notebook")
    x.add_argument("action", choices=["show", "propose"])
    x.add_argument("--role", required=True, choices=["design", "cryptanalysis"])
    x.add_argument("--file", help="propose: the complete candidate notebook")
    x.add_argument("--rationale", default="")
    x.add_argument("--ready", action="store_true")
    x = lg.add_parser("generator")
    x.add_argument("action", choices=["publish"])
    x.add_argument("--path", required=True, help="a version directory: manifest.json, Generate.lean, Certificate.lean")
    x.add_argument("--ready", action="store_true")
    x = lg.add_parser("ci", help="run the DAG's ci/learning CLI from its main checkout")
    x.add_argument("args", nargs=argparse.REMAINDER)

    return ap


def dispatch(ctl: C.Controller, a) -> dict | None:
    cmd = a.cmd
    sub = getattr(a, "sub", None)
    if cmd == "doctor":
        return ctl.doctor()
    if cmd == "sync":
        return ctl.sync()
    if cmd == "status":
        return ctl.status()
    if cmd == "goals":
        return ctl.goals_list() if sub == "list" else ctl.goals_show(a.fingerprint)
    if cmd == "goal":
        if sub == "prepare":
            return ctl.goal_prepare(load(a.file), Path(a.dir) if a.dir else None, a.distinct)
        if sub == "review":
            return ctl.goal_review(Path(a.dir))
        return ctl.goal_register(Path(a.dir))
    if cmd == "propose":
        items = load(a.file)
        return ctl.propose(items if isinstance(items, list) else [items])
    if cmd == "next":
        return ctl.next(minutes=a.minutes, provider=a.provider)
    if cmd == "done":
        return ctl.done(a.task, transcript_path=a.transcript)
    if cmd == "resume":
        return ctl.resume(a.task)
    if cmd == "wait-gate":
        return ctl.wait_gate(timeout_minutes=a.timeout, poll_seconds=a.poll)
    if cmd == "pause":
        return ctl.pause(off=a.off)
    if cmd == "stop":
        return ctl.stop(a.task)
    if cmd == "worker-verify":
        res = ctl.worker_verify(Path(a.dir))
        if not res["ok"]:
            raise C.VerificationError(json.dumps(res))
        return res
    if cmd == "pr":
        return ctl.pr_fetch(a.task, a.pr)
    if cmd == "hooks":
        return H.install_hooks(ctl, provider=a.provider)
    if cmd == "hook":
        raw = sys.stdin.read() if not sys.stdin.isatty() else ""
        try:
            data = json.loads(raw) if raw.strip() else {}
        except json.JSONDecodeError:
            data = {}
        return H.handle_event(ctl, a.event, data if isinstance(data, dict) else {})
    if cmd == "gc":
        return ctl.gc(dry_run=a.dry_run, retention_days=a.retention_days)
    if cmd == "skills":
        return {"changed": C.skills_sync()} if a.action == "sync" else {"differ": C.skills_diff()}
    if cmd == "learning":
        from research.learning import Learning, LearningError
        lc = Learning(ctl)
        try:
            if sub == "doctor":
                return lc.doctor()
            if sub == "notebook":
                if a.action == "show":
                    return lc.notebook_show(a.role)
                if not a.file:
                    raise C.ProtocolError("notebook propose needs --file")
                return lc.notebook_propose(a.role, Path(a.file), a.rationale, a.ready)
            if sub == "generator":
                return lc.generator_publish(Path(a.path), a.ready)
            args = a.args[1:] if a.args[:1] == ["--"] else a.args
            return lc.dag_ci(*args, cwd=Path.cwd())
        except LearningError as e:
            raise C.ProtocolError(str(e)) from e
    raise SystemExit(f"unknown command {cmd}")


def main(argv: list[str] | None = None) -> int:
    a = parser().parse_args(argv)
    if a.cmd == "skills":
        out = {"changed": C.skills_sync()} if a.action == "sync" else {"differ": C.skills_diff()}
        print(json.dumps(out, indent=1))
        return 0
    repo = a.repo or os.environ.get("SIGABA_REPO") or checkout_repo() or default_repo()
    if not repo:
        print(json.dumps({"error": "no DAG repository: set --repo or DAG_REPO_URL"}))
        return 2
    try:
        ctl = C.Controller(Path(a.home), repo)
        out = dispatch(ctl, a)
    except C.ProtocolError as e:
        print(json.dumps({"error": str(e), "kind": "protocol"}))
        return 2
    except C.VerificationError as e:
        try:
            detail = json.loads(str(e))
        except json.JSONDecodeError:
            detail = str(e)
        print(json.dumps({"error": "verification failed", "kind": "verification",
                          "detail": detail}, indent=1))
        return 5
    except RemoteError as e:
        print(json.dumps({"error": str(e), "kind": e.kind}))
        return 3 if e.kind == "permission" else 4
    if out is not None:
        print(json.dumps(out, indent=1, default=str))
    return 0


if __name__ == "__main__":
    sys.exit(main())
