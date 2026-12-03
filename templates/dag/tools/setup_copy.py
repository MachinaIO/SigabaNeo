#!/usr/bin/env python3
"""Make a repository created from this DAG repository's template your own DAG.

Run it once in a clone of your new repository (see TEMPLATE.md):

    python3 tools/setup_copy.py            # shows what it would change
    python3 tools/setup_copy.py --apply    # changes the files and commits; push it yourself

It makes you the only submitter whose passing pull requests are merged automatically
(`meta/trusted.json`) and the owner of the maintainers' paths (`.github/CODEOWNERS`). It does not
push: push the commit to `main` yourself.
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = "{{REPO}}"


def sh(*args: str) -> str:
    r = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"{' '.join(args)}: {r.stderr.strip()}")
    return r.stdout.strip()


def main(argv: list[str]) -> int:
    apply = "--apply" in argv
    view = json.loads(sh("gh", "repo", "view", "--json", "nameWithOwner,visibility"))
    repo, visibility = view["nameWithOwner"], view["visibility"]
    login = sh("gh", "api", "user", "--jq", ".login")
    if repo.lower() == UPSTREAM.lower():
        sys.exit(f"this is {UPSTREAM} itself; run this in a copy made from the template")
    print(f"repository: {repo} ({visibility.lower()}); you: {login}")
    if visibility != "PRIVATE":
        print(f"warning: {repo} is not private: everything pushed to it is public.")

    trusted = ROOT / "meta/trusted.json"
    t = json.loads(trusted.read_text())
    new_t = dict(t, accept=[login], automerge=[login])
    codeowners = ROOT / ".github/CODEOWNERS"
    co = codeowners.read_text()
    new_co = re.sub(r"(?m)^(/\S+\s+)@\S+$", lambda m: m.group(1) + "@" + login, co)

    changes = []
    if new_t != t:
        changes.append(f"meta/trusted.json: accept/automerge {t.get('accept')} -> [{login}]")
    if new_co != co:
        changes.append(f".github/CODEOWNERS: maintainers' paths owned by @{login}")
    if not changes:
        print("nothing to change")
    for c in changes:
        print(("changing " if apply else "would change ") + c)
    if apply and changes:
        trusted.write_text(json.dumps(new_t, indent=1) + "\n")
        codeowners.write_text(new_co)
        sh("git", "add", "meta/trusted.json", ".github/CODEOWNERS")
        sh("git", "commit", "-q", "-m", f"Make {repo} its owner's DAG")
        print("committed; push it to main yourself.")
    elif changes:
        print("run with --apply to make these changes")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
