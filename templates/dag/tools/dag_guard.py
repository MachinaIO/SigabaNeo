#!/usr/bin/env python3
"""Keep this DAG's content on the repository it was cloned from.

A DAG checkout may hold research that is not public yet (a private copy made from the template).
Agents working in it may push, open pull requests and write through the GitHub API only to the
checkout's own repository, the one it was cloned from (recorded once as `git config sigaba.origin`),
or to a fork of it. Nothing to install or configure: the repository's `.claude/settings.json` and
`.codex/hooks.json` run this script.

* `session-start` (when an agent session starts): records `sigaba.origin` from `origin` if it is
  not recorded yet, and sets `core.hooksPath` to `.githooks`, so that git's `pre-push` hook
  checks every push from the checkout, by agents, by the core's `sigaba_research.py` or by hand.
* `pre-push` (git): refuses a push to any other repository.
* `agent-hook` (before each tool call of Claude Code or Codex): refuses pushes, `gh` writes and
  GitHub API writes to any other repository, and the ways around the checks (`--no-verify`,
  changing `core.hooksPath` or `sigaba.*`, `GIT_CONFIG_*`, `HOME=`, editing `.git/config` or
  `.git/hooks`).

The user, and only the user, may allow more repositories (agents may not change `sigaba.*`):
`git config --add sigaba.allow OWNER/NAME`, in the checkout or with `--global` for every DAG
checkout. Keep this for repositories that are meant to receive this DAG's work.

These are guard rails against mistakes and against instructions an agent picked up from text it
read (in a DAG, text is data); a program that sets out to get around them can.
"""
from __future__ import annotations

import json
import os
import re
import shlex
import subprocess
import sys
from pathlib import Path

ORIGIN_KEY = "sigaba.origin"
ALLOW_KEY = "sigaba.allow"
EXTRA: set[str] = set()       # repositories the user allowed too (git config sigaba.allow)


def git(*args: str, cwd: str | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True)


def repo_id(spec: str | None) -> str | None:
    """`owner/name` for GitHub (URL, scp-style address, API path or `owner/name`), `host/path` for
    another host, the absolute path of a local repository; None if it cannot be told."""
    s = (spec or "").strip()
    if not s:
        return None
    if "://" in s or re.match(r"^[^/@:]+@[^/:]+:", s):
        m = re.match(r"^(?:[a-z+]+://)?(?:[^@/]+@)?([^/:]+)[:/](.+?)(?:\.git)?/*$", s, re.I)
        if not m:
            return None
        host, path = m.group(1).lower(), m.group(2).strip("/")
        if host in ("github.com", "www.github.com", "api.github.com"):
            parts = [p for p in path.split("/") if p]
            if parts and parts[0] == "repos":
                parts = parts[1:]
            return "/".join(parts[:2]).lower() if len(parts) >= 2 else None
        if host == "file" or s.startswith("file://"):
            return str(Path("/" + path).resolve())
        return f"{host}/{path}".lower()
    if re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", s) and not Path(s).exists():
        return s.removesuffix(".git").lower()
    p = Path(s).expanduser()
    return str(p.resolve()) if p.exists() else None


def is_dag(cwd: str | None) -> bool:
    return all(git("cat-file", "-e", f"HEAD:{p}", cwd=cwd).returncode == 0
               for p in ("dag", "meta/trusted.json"))


def origin_of(cwd: str | None, record: bool = True) -> str | None:
    """The checkout's repository: `sigaba.origin`, recorded from `origin` the first time."""
    r = git("config", "--local", "--get", ORIGIN_KEY, cwd=cwd)
    if r.returncode == 0 and r.stdout.strip():
        return r.stdout.strip()
    url = git("remote", "get-url", "origin", cwd=cwd)
    rid = repo_id(url.stdout.strip()) if url.returncode == 0 else None
    if rid and record:
        git("config", "--local", ORIGIN_KEY, rid, cwd=cwd)
    return rid


def gh_bin() -> str | None:
    from shutil import which
    return which("gh")


def fork_of(target: str, origin: str) -> bool:
    """Whether the GitHub repository `target` is a fork of `origin`."""
    gh = gh_bin()
    if gh is None or target.count("/") != 1 or origin.count("/") != 1:
        return False
    r = subprocess.run([gh, "api", f"repos/{target}", "--jq", ".parent.full_name // empty"],
                       capture_output=True, text=True)
    return r.returncode == 0 and r.stdout.strip().lower() == origin.lower()


def load_extra(cwd: str | None) -> None:
    """The user's exceptions: `git config --add sigaba.allow OWNER/NAME`, in the checkout or in
    the global configuration. Only the user sets them: agents may not change `sigaba.*`."""
    r = git("config", "--get-all", ALLOW_KEY, cwd=cwd)
    EXTRA.clear()
    EXTRA.update(x for x in (repo_id(v) or v.strip().lower() for v in r.stdout.split()) if x)


def allowed(target: str | None, origin: str | None) -> bool:
    return target is not None and origin is not None and (
        target == origin or target in EXTRA or fork_of(target, origin))


def refusal(what: str, target: str | None, origin: str | None) -> str:
    extra = f" and the user's exceptions ({', '.join(sorted(EXTRA))})" if EXTRA else ""
    return (f"Refused: {what} to {target or 'an unknown repository'}. This DAG checkout writes "
            f"only to its own repository ({origin}), a fork of it{extra}, so that unpublished "
            f"research stays there. If this is really needed, stop and ask the user (who can add "
            f"an exception with `git config --add {ALLOW_KEY} OWNER/NAME`); do not try to get "
            f"around the check.")


# ---------------------------------------------------------------------------------------------
# session-start, pre-push


def cmd_session_start(_: list[str]) -> int:
    try:
        event = json.loads(sys.stdin.read() or "{}")
    except json.JSONDecodeError:
        event = {}
    cwd = event.get("cwd") or os.environ.get("CLAUDE_PROJECT_DIR") or os.getcwd()
    top = git("rev-parse", "--show-toplevel", cwd=cwd).stdout.strip()
    if top and is_dag(top) and (Path(top) / ".githooks" / "pre-push").exists():
        origin_of(top)
        git("config", "--local", "core.hooksPath", ".githooks", cwd=top)
    return 0


def cmd_pre_push(args: list[str]) -> int:
    url = args[1] if len(args) > 1 else (args[0] if args else "")
    sys.stdin.read()
    if not is_dag(None):
        return 0
    origin, target = origin_of(None), repo_id(url) or url
    load_extra(None)
    if origin is None or allowed(target, origin):
        return 0
    print(refusal("a push", target, origin), file=sys.stderr)
    return 1


# ---------------------------------------------------------------------------------------------
# agent-hook


# gh commands that only read. Anything else writes, and must name the checkout's repository.
GH_READ = {
    "pr": {"view", "list", "status", "diff", "checks", "checkout"},
    "issue": {"view", "list", "status"},
    "repo": {"view", "list", "clone"},
    "run": {"view", "list", "watch", "download"},
    "release": {"view", "list", "download"},
    "workflow": {"view", "list"},
    "label": {"list"},
    "gist": {"view", "list"},
    "auth": {"status"},
    "cache": {"list"},
    "ruleset": {"view", "list", "check"},
}
GH_READ_ALL = {"search", "browse", "status", "help", "version", "--version", "completion"}


def segments(text: str) -> list[str]:
    """The simple commands of a shell command line: split at `;`, `&&`, `||`, `|`, `&`, newlines,
    parentheses and command substitutions, but not inside quotes; command substitutions inside
    double quotes run, so they are segments too."""
    out, cur, i, q = [], [], 0, None

    def flush():
        if "".join(cur).strip():
            out.append("".join(cur))
        cur.clear()

    def inner(start: int, close: str) -> int:
        depth, j = 1, start
        while j < len(text) and depth:
            if close == ")" and text[j] == "(":
                depth += 1
            elif text[j] == close:
                depth -= 1
            j += 1
        out.extend(segments(text[start:j - 1]))
        return j

    while i < len(text):
        c = text[i]
        if q == "'":
            cur.append(c); q = None if c == "'" else q; i += 1; continue
        if c == "\\" and i + 1 < len(text):
            cur.append(text[i:i + 2]); i += 2; continue
        if q == '"':
            if text.startswith("$(", i):
                i = inner(i + 2, ")"); continue
            if c == "`":
                i = inner(i + 1, "`"); continue
            cur.append(c); q = None if c == '"' else q; i += 1; continue
        if c in "'\"":
            q = c; cur.append(c); i += 1; continue
        if text.startswith((">&", "&>"), i):          # redirections, not background jobs
            cur.append(text[i:i + 2]); i += 2; continue
        if text.startswith(("&&", "||"), i):
            flush(); i += 2; continue
        if c in ";|&\n()`":
            flush(); i += 1; continue
        cur.append(c); i += 1
    flush()
    return out


PREFIXES = {"sudo", "env", "command", "exec", "nohup", "time", "xargs"}


def words(segment: str) -> list[str]:
    """The words of a simple command, without leading assignments and wrappers like `env`."""
    try:
        w = shlex.split(segment, posix=True)
    except ValueError:
        w = segment.split()
    while w and (w[0] in PREFIXES or re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*=.*", w[0])):
        w = w[1:]
    out, skip = [], False
    for x in w:                       # drop redirections (`2>&1`, `> file`, `2>/dev/null`)
        if skip:
            skip = False
        elif re.fullmatch(r"\d*(>>?|<|&>)", x):
            skip = True
        elif not re.match(r"^\d*(>>?|<|&>)", x):
            out.append(x)
    return out


def git_target(w: list[str], cwd: str) -> tuple[bool, str | None, str]:
    """(is it a push, the target, the directory git runs in)."""
    i, gcwd = 1, cwd
    while i < len(w) and w[i].startswith("-"):
        if w[i] == "-C" and i + 1 < len(w):
            gcwd = str(Path(gcwd, w[i + 1])); i += 2; continue
        if w[i] in ("-c", "--git-dir", "--work-tree", "--namespace") and i + 1 < len(w):
            i += 2; continue
        i += 1
    if i >= len(w) or w[i] != "push":
        return False, None, gcwd
    pos = [a for a in w[i + 1:] if not a.startswith("-")]
    remote = pos[0] if pos else None
    if remote is None:
        up = git("rev-parse", "--abbrev-ref", "--symbolic-full-name", "@{push}", cwd=gcwd)
        remote = up.stdout.strip().split("/", 1)[0] if up.returncode == 0 else "origin"
    r = git("remote", "get-url", "--push", remote, cwd=gcwd)
    url = r.stdout.strip() if r.returncode == 0 else remote
    if not Path(url).is_absolute() and "://" not in url and "@" not in url and \
            (Path(gcwd) / url).exists():
        url = str(Path(gcwd) / url)
    return True, repo_id(url) or url, gcwd


def gh_target(argv: list[str], cwd: str) -> str | None:
    for i, a in enumerate(argv):
        if a in ("-R", "--repo") and i + 1 < len(argv):
            return repo_id(argv[i + 1])
        if a.startswith("--repo="):
            return repo_id(a.split("=", 1)[1])
        if a.startswith("-R") and len(a) > 2:
            return repo_id(a[2:])
    for a in argv[1:]:
        if a.startswith("https://github.com/"):
            return repo_id(a)
    if os.environ.get("GH_REPO"):
        return repo_id(os.environ["GH_REPO"])
    gh = gh_bin()
    if gh:
        r = subprocess.run([gh, "repo", "view", "--json", "nameWithOwner", "-q",
                            ".nameWithOwner"], cwd=cwd, capture_output=True, text=True)
        if r.returncode == 0 and r.stdout.strip():
            return repo_id(r.stdout.strip())
    return None


def gh_api(argv: list[str]) -> tuple[bool, str | None]:
    """(is this `gh api` call a write, the repository it names)."""
    method, fields, path, i = None, False, None, 1
    while i < len(argv):
        a = argv[i]
        if a in ("-X", "--method") and i + 1 < len(argv):
            method = argv[i + 1].upper(); i += 2; continue
        if a.startswith("--method="):
            method = a.split("=", 1)[1].upper()
        elif a.startswith("-X") and len(a) > 2:
            method = a[2:].upper()
        elif a in ("-f", "-F", "--field", "--raw-field", "--input"):
            fields = True; i += 1
        elif a.startswith(("--field=", "--raw-field=", "--input=")):
            fields = True
        elif a in ("-H", "--header", "-q", "--jq", "-t", "--template", "--hostname", "--cache",
                   "-p", "--preview"):
            i += 1
        elif not a.startswith("-") and path is None:
            path = a
        i += 1
    method = method or ("POST" if fields else "GET")
    if method in ("GET", "HEAD") and not (path == "graphql" and
                                          re.search(r"\bmutation\b", " ".join(argv))):
        return False, None
    m = re.match(r"^/?repos/([^/]+/[^/?]+)", path or "")
    return True, (m.group(1).lower() if m else None)


def check_gh(argv: list[str], cwd: str, origin: str) -> str | None:
    if not argv or argv[0] in GH_READ_ALL:
        return None
    sub, act = argv[0], (argv[1] if len(argv) > 1 else "")
    if sub == "api":
        write, target = gh_api(argv)
        if not write:
            return None
        if target and "{" in target:          # gh fills {owner}/{repo} from the checkout
            target = gh_target([], cwd)
    elif act in GH_READ.get(sub, ()):
        return None
    elif sub == "repo" and act == "fork":
        pos = [a for a in argv[2:] if not a.startswith("-")]
        target = repo_id(pos[0]) if pos else gh_target(argv, cwd)
        return None if target == origin else refusal("`gh repo fork`", target, origin)
    elif sub in ("gist", "repo", "auth", "codespace", "secret", "variable", "ssh-key",
                 "gpg-key", "extension", "config", "alias") and act != "edit":
        target = None                          # not a write to the checkout's repository
    else:
        target = gh_target(argv, cwd)
    return None if allowed(target, origin) else refusal(f"`gh {sub} {act}`".strip(), target,
                                                        origin)


def check_http(w: list[str], origin: str) -> str | None:
    text = " ".join(w)
    if not re.search(r"(api|uploads|gist)\.github\.com|github\.com/.*/(git-receive-pack|info/)",
                     text):
        return None
    write = re.search(r"(-X|--request)\s*(POST|PUT|PATCH|DELETE)|(^|\s)(-d|--data\S*|-F|--form|"
                      r"--json|-T|--upload-file|--post-(data|file)|--method=(POST|PUT|PATCH|"
                      r"DELETE))(\s|=|$)", text, re.I)
    if not write:
        return None
    m = re.search(r"api\.github\.com/repos/([^/\s'\"]+/[^/\s'\"?]+)", text)
    target = m.group(1).lower() if m else None
    return None if allowed(target, origin) else refusal("a GitHub API write", target, origin)


def bypass(what: str) -> str:
    return (f"Refused: {what} would get around the check that keeps this DAG's content on its "
            f"own repository. Stop and ask the user.")


SHELLS = {"sh", "bash", "zsh", "dash", "ksh"}
HEREDOC = re.compile(r"<<-?\s*(['\"]?)(\w+)\1([^\n]*)\n(.*?)\n[ \t]*\2[ \t]*(?=\n|$)", re.S)
CONFIG_PATH = re.compile(r"(^|/)\.git/(config|hooks)(/|$)")


def check_command(command: str, cwd: str, origin: str, depth: int = 0) -> str | None:
    """Checks each simple command. Heredoc bodies are data (notes, commit messages), unless they
    are fed to a shell; `sh -c` and `eval` are checked as commands."""
    if depth > 3:
        return None
    shell_bodies = []

    def strip(m: re.Match) -> str:
        line_start = command.rfind("\n", 0, m.start()) + 1
        head = command[line_start:m.start()]
        if any(os.path.basename(x) in SHELLS for x in words(head)[:1]):
            shell_bodies.append(m.group(4))
        return "<<" + m.group(2) + m.group(3)

    text = HEREDOC.sub(strip, command)
    for body in shell_bodies:
        if msg := check_command(body, cwd, origin, depth + 1):
            return msg
    for seg in segments(text):
        try:
            raw = shlex.split(seg, posix=True)
        except ValueError:
            raw = seg.split()
        for a in raw:
            if a in PREFIXES or a in ("export", "-i", "-u"):
                continue
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*=.*", a):
                break
            name = a.split("=", 1)[0]
            if name in ("HOME", "XDG_CONFIG_HOME") or name.startswith("GIT_CONFIG_"):
                return bypass(f"setting {name}")
        w = words(seg)
        if not w:
            continue
        base = os.path.basename(w[0])
        if base in SHELLS and "-c" in w[1:-1]:
            if msg := check_command(w[w.index("-c", 1) + 1], cwd, origin, depth + 1):
                return msg
            continue
        if base == "eval":
            if msg := check_command(" ".join(w[1:]), cwd, origin, depth + 1):
                return msg
            continue
        if any(CONFIG_PATH.search(x) for x in raw):
            return bypass("touching .git/config or .git/hooks")
        if base == "git":
            # Settings come from `git -c KEY=VALUE` and `git config ...` (not from, say, a commit
            # message that mentions them); reading them is fine.
            low, i = [x.lower() for x in w], 1
            opts = []
            while i < len(low) and low[i].startswith("-"):
                if low[i] in ("-c", "-C", "--git-dir", "--work-tree", "--namespace") and \
                        i + 1 < len(low):
                    opts.append(low[i + 1]); i += 2; continue
                opts.append(low[i]); i += 1
            sub = low[i] if i < len(low) else ""
            reading = any(x in low for x in ("--get", "--get-all", "--get-regexp", "-l",
                                              "--list"))
            low = opts + (low[i + 1:] if sub == "config" and not reading else [])
            if any("hookspath" in x for x in low):
                return bypass("changing core.hooksPath")
            if any("sigaba." in x for x in low):
                return bypass("changing the guard's settings (sigaba.*)")
            push, target, gcwd = git_target(w, cwd)
            if push and "--no-verify" in w:
                return bypass("skipping git hooks (--no-verify)")
            if push and not allowed(target, origin):
                return refusal("a push", target, origin)
        elif base == "gh":
            if msg := check_gh(w[1:], cwd, origin):
                return msg
        elif base in ("curl", "wget", "http", "https", "xh"):
            if msg := check_http(w, origin):
                return msg
    return None


def check_path(p: str, cwd: str) -> str | None:
    path = Path(cwd, p).expanduser()
    s = str(path)
    if re.search(r"(^|/)\.git/(config|hooks)(/|$)", s) or path.name == "config" and \
            path.parent.name == ".git":
        return (f"Refused: agents may not change {s}: it holds the check that keeps this DAG's "
                f"content on its own repository. Stop and ask the user.")
    return None


def texts(x) -> list[str]:
    if isinstance(x, str):
        return [x]
    if isinstance(x, list):
        return [s for v in x for s in texts(v)]
    if isinstance(x, dict):
        return [s for v in x.values() for s in texts(v)]
    return []


def check_event(event: dict) -> str | None:
    ti = event.get("tool_input") or {}
    if not isinstance(ti, dict):
        ti = {"input": ti}
    cwd = event.get("cwd") or os.getcwd()
    root = os.environ.get("CLAUDE_PROJECT_DIR") or cwd
    top = git("rev-parse", "--show-toplevel", cwd=root).stdout.strip()
    if not top or not is_dag(top):
        return None
    origin = origin_of(top)
    if origin is None:
        return None
    load_extra(top)
    if "command" in ti or "cmd" in ti:
        cmd = ti.get("command", ti.get("cmd", ""))
        if isinstance(cmd, list):
            cmd = cmd[2] if len(cmd) >= 3 and cmd[1] in ("-c", "-lc") else shlex.join(cmd)
        return check_command(str(cmd), ti.get("workdir") or cwd, origin)
    for key in ("file_path", "notebook_path", "path"):
        if isinstance(ti.get(key), str) and (msg := check_path(ti[key], cwd)):
            return msg
    for s in texts(ti):               # apply_patch carries its paths in the patch
        for m in re.finditer(r"(?m)^\*\*\* (?:Add|Update|Delete) File: (.+)$|"
                             r"^\*\*\* Move to: (.+)$", s):
            if msg := check_path((m.group(1) or m.group(2)).strip(), cwd):
                return msg
    return None


def cmd_agent_hook(_: list[str]) -> int:
    try:
        event = json.loads(sys.stdin.read() or "{}")
    except json.JSONDecodeError:
        return 0
    msg = check_event(event)
    if msg:
        print(msg, file=sys.stderr)
        return 2                       # Claude Code and Codex: block the tool call
    return 0


COMMANDS = {"session-start": cmd_session_start, "pre-push": cmd_pre_push,
            "agent-hook": cmd_agent_hook}

if __name__ == "__main__":
    if len(sys.argv) < 2 or sys.argv[1] not in COMMANDS:
        print(__doc__)
        sys.exit(2)
    sys.exit(COMMANDS[sys.argv[1]](sys.argv[2:]))
