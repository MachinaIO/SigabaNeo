#!/usr/bin/env python3
"""sigaba automerge: zero-secret admin local auto-merger for SigabaPark / DAG repos.

Runs under the repository admin's already-authenticated `gh` CLI.
Merges ONLY open, non-draft PRs whose latest commit passed the exact required CI
commit status (`sigaba/gate`), and automatically updates behind branches (e.g. stacked
PRs) so agents never need to wait for `main` merges.

GitHub Branch Protection on `main` (requiring `sigaba/gate` and up-to-date
branches, with admin bypass disabled) enforces that unverified PRs can never
be merged even by this script.

Examples:
    python3 python/sigaba_automerge.py --repo MachinaIO/SigabaPark --dry-run --once
    python3 python/sigaba_automerge.py --repo MachinaIO/SigabaPark --interval 30
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any


def _run(cmd: list[str], timeout: int = 30) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)


def current_gh_login() -> str:
    r = _run(["gh", "api", "user", "--jq", ".login"])
    if r.returncode != 0:
        raise RuntimeError(f"gh auth check failed: {r.stderr.strip()}")
    return r.stdout.strip()


def expected_admin(dag_dir: Path | None) -> str | None:
    if not dag_dir:
        return None
    p = dag_dir / "meta" / "config.json"
    if not p.exists():
        return None
    data = json.loads(p.read_text())
    admin = data.get("admin")
    return str(admin).strip() if admin else None


def list_open_prs(repo: str) -> list[dict[str, Any]]:
    cmd = [
        "gh",
        "pr",
        "list",
        "-R",
        repo,
        "--state",
        "open",
        "--limit",
        "100",
        "--json",
        "number,title,isDraft,headRefOid,headRefName,baseRefName,mergeStateStatus,statusCheckRollup",
    ]
    r = _run(cmd)
    if r.returncode != 0:
        raise RuntimeError(f"gh pr list failed: {r.stderr.strip()}")
    return json.loads(r.stdout)


def check_decide_passed(pr: dict[str, Any], check_name: str = "sigaba/gate") -> bool:
    """Return True iff the exact required CI status/check succeeded on the PR's head commit."""
    rollup = pr.get("statusCheckRollup") or []
    matched = False
    for c in rollup:
        name = c.get("context") or c.get("name") or ""
        if name == check_name:
            matched = True
            concl = (c.get("state") or c.get("conclusion") or "").upper()
            if concl != "SUCCESS":
                return False
    return matched


def evaluate_pr(pr: dict[str, Any], check_name: str = "sigaba/gate") -> tuple[str, str]:
    """Decide action for a single PR: ('merge' | 'update' | 'skip', reason)."""
    if pr.get("isDraft"):
        return "skip", "draft"
    if pr.get("baseRefName") != "main":
        return "skip", f"stacked on non-main base ({pr.get('baseRefName')})"
    state = (pr.get("mergeStateStatus") or "").upper()
    if state == "BEHIND":
        return "update", "branch behind main; update to re-verify"
    if state in ("DIRTY", "CONFLICTING"):
        return "skip", f"merge conflict ({state})"
    if not check_decide_passed(pr, check_name):
        return "skip", f"waiting for CI check '{check_name}'"
    return "merge", "CI passed and branch up to date"


def process_once(
    repo: str,
    check_name: str = "sigaba/gate",
    dry_run: bool = False,
) -> list[dict[str, Any]]:
    """Evaluate all open PRs and merge/update eligible ones."""
    results: list[dict[str, Any]] = []
    for pr in list_open_prs(repo):
        num = pr["number"]
        sha = pr.get("headRefOid", "")
        action, reason = evaluate_pr(pr, check_name)
        entry = {"pr": num, "sha": sha[:12], "action": action, "reason": reason, "ok": True}

        if action == "update":
            if dry_run:
                print(f"[dry-run] PR #{num}: update-branch ({reason})", flush=True)
            else:
                r = _run(["gh", "pr", "update-branch", str(num), "-R", repo])
                entry["ok"] = r.returncode == 0
                status = "updated" if entry["ok"] else f"update failed: {r.stderr.strip()}"
                print(f"PR #{num}: {status}", flush=True)
        elif action == "merge":
            if dry_run:
                print(f"[dry-run] PR #{num}: squash merge {sha[:12]} ({reason})", flush=True)
            else:
                r = _run([
                    "gh",
                    "pr",
                    "merge",
                    str(num),
                    "-R",
                    repo,
                    "--squash",
                    "--delete-branch",
                    "--match-head-commit",
                    sha,
                ])
                entry["ok"] = r.returncode == 0
                status = "merged" if entry["ok"] else f"merge failed: {r.stderr.strip()}"
                print(f"PR #{num}: {status}", flush=True)
        results.append(entry)
    return results


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Zero-secret admin local auto-merger.")
    ap.add_argument("--repo", required=True, help="GitHub OWNER/REPO")
    ap.add_argument("--dag", type=Path, default=None, help="Optional local DAG checkout to verify meta/config.json admin")
    ap.add_argument("--check", default="sigaba/gate", help="Exact required CI status context (default: sigaba/gate)")
    ap.add_argument("--interval", type=int, default=30, help="Poll interval in seconds")
    ap.add_argument("--once", action="store_true", help="Run a single pass and exit")
    ap.add_argument("--dry-run", action="store_true", help="Print actions without mutating GitHub")
    args = ap.parse_args(argv)

    admin = expected_admin(args.dag)
    if admin:
        login = current_gh_login()
        if login.lower() != admin.lower():
            print(
                f"error: logged-in gh user '{login}' does not match meta/config.json admin '{admin}'",
                file=sys.stderr,
            )
            return 3

    print(f"sigaba automerge watching {args.repo} (check='{args.check}', interval={args.interval}s)", flush=True)
    while True:
        try:
            process_once(args.repo, args.check, args.dry_run)
        except Exception as e:
            print(f"warning: poll failed: {e}", file=sys.stderr, flush=True)
        if args.once:
            return 0
        time.sleep(max(5, args.interval))


if __name__ == "__main__":
    raise SystemExit(main())
