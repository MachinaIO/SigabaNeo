"""Tests for tools/dag_guard.py. Run: python3 -m unittest tools/test_dag_guard.py

Each test uses its own HOME, local bare repositories as remotes, and a stand-in `gh` that knows
no repository, so nothing reaches GitHub.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class GuardTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        t = Path(self.tmp.name)
        (t / "home").mkdir()
        (t / "bin").mkdir()
        (t / "bin/gh").write_text("#!/bin/sh\nexit 1\n")
        (t / "bin/gh").chmod(0o755)
        self.env = {k: v for k, v in os.environ.items()
                    if not k.startswith(("GIT_", "GH_", "CLAUDE"))}
        self.env.update(HOME=str(t / "home"), PATH=f"{t / 'bin'}:{os.environ['PATH']}",
                        GIT_CONFIG_NOSYSTEM="1", GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@e",
                        GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@e")
        self.origin, self.other = t / "origin.git", t / "other.git"
        for b in (self.origin, self.other):
            self.run_("git", "init", "-q", "--bare", "-b", "main", str(b))
        seed = t / "seed"
        seed.mkdir()
        self.run_("git", "init", "-q", "-b", "main", cwd=seed)
        for p in ("dag/x.md", "meta/trusted.json", "tools/dag_guard.py", ".githooks/pre-push"):
            (seed / p).parent.mkdir(parents=True, exist_ok=True)
            src = ROOT / p
            shutil.copy2(src, seed / p) if src.exists() else (seed / p).write_text("{}\n")
        self.run_("git", "add", ".", cwd=seed)
        self.run_("git", "commit", "-qm", "dag", cwd=seed)
        self.run_("git", "push", "-q", str(self.origin), "main", cwd=seed)
        self.dag = t / "dag"
        self.run_("git", "clone", "-q", str(self.origin), str(self.dag))
        self.run_("git", "remote", "add", "other", str(self.other), cwd=self.dag)
        self.guard("session-start", input=json.dumps({"cwd": str(self.dag)}))

    def tearDown(self):
        self.tmp.cleanup()

    def run_(self, *args, cwd=None, input=None, env=None):
        return subprocess.run(args, cwd=cwd, env=env or self.env, input=input,
                              capture_output=True, text=True)

    def guard(self, *args, input=""):
        return self.run_(sys.executable, str(ROOT / "tools/dag_guard.py"), *args, input=input)

    def git(self, *args):
        return self.run_("git", *args, cwd=self.dag)

    def bash(self, cmd):
        return self.guard("agent-hook", input=json.dumps(
            {"tool_name": "Bash", "tool_input": {"command": cmd}, "cwd": str(self.dag)})).returncode

    # session-start and pre-push --------------------------------------------------------------

    def test_session_start_records_the_origin(self):
        self.assertEqual(self.git("config", "core.hooksPath").stdout.strip(), ".githooks")
        self.assertEqual(self.git("config", "sigaba.origin").stdout.strip(),
                         str(self.origin.resolve()))

    def test_push_to_origin(self):
        self.assertEqual(self.git("push", "-q", "origin", "HEAD:refs/heads/b").returncode, 0)

    def test_push_elsewhere_is_refused(self):
        r = self.git("push", "-q", "other", "main")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("Refused: a push", r.stderr)
        self.assertEqual(self.run_("git", "branch", cwd=self.other).stdout, "")

    def test_changing_origin_does_not_help(self):
        self.git("remote", "set-url", "origin", str(self.other))
        self.assertNotEqual(self.git("push", "-q", "origin", "main").returncode, 0)

    def test_not_a_dag(self):
        plain = Path(self.tmp.name) / "plain"
        plain.mkdir()
        self.run_("git", "init", "-q", cwd=plain)
        r = self.guard("session-start", input=json.dumps({"cwd": str(plain)}))
        self.assertEqual(r.returncode, 0)
        self.assertEqual(self.run_("git", "config", "core.hooksPath", cwd=plain).stdout, "")

    # agent-hook --------------------------------------------------------------------------------

    def test_agent_hook(self):
        cases = {
            "git push origin HEAD:refs/heads/b": 0,
            "git push other main": 2,
            f"git push {self.other} main": 2,
            "cd sub && git push other main": 2,
            "git push --no-verify origin main": 2,
            "git -c core.hooksPath=/dev/null push origin main": 2,
            "git config --unset core.hooksPath": 2,
            "git config sigaba.origin alice/x": 2,
            "git config --get sigaba.origin": 0,
            "git config --get core.hooksPath": 0,
            "HOME=/tmp/x git push origin main": 2,
            "echo x >> .git/config": 2,
            "gh pr create -R MachinaIO/SigabaPark --title t --body b": 2,
            "gh pr comment 1 -R MachinaIO/SigabaPark --body x": 2,
            "gh issue create -R someone/else --title t": 2,
            "gh gist create notes.md --public": 2,
            "gh repo create alice/leak --public --source . --push": 2,
            "gh api -X POST repos/MachinaIO/SigabaPark/issues -f title=t": 2,
            "gh api graphql -f query='mutation { x }'": 2,
            "curl -X POST https://api.github.com/repos/a/b/issues -d '{}'": 2,
            "gh pr view 3 -R MachinaIO/SigabaPark": 0,
            "gh pr list -R MachinaIO/SigabaPark --state closed": 0,
            "gh api repos/MachinaIO/SigabaPark/pulls": 0,
            "gh search code foo": 0,
            "git fetch upstream && git merge upstream/main": 0,
            "lake build && git status": 0,
            "env HOME=/tmp/x git push origin main": 2,
            "export GIT_CONFIG_GLOBAL=/tmp/c": 2,
            "bash -c 'git push other main'": 2,
            "eval git push other main": 2,
            "bash <<'EOF'\ngit push other main\nEOF": 2,
            # Text that mentions these things is data: notes, commit messages.
            "cat > dag/Notes/a.md <<'EOF'\nnever git push --no-verify, never hooksPath\nEOF": 0,
            "git commit -m 'explain why git push --no-verify is refused'": 0,
            "git commit -m 'set git config sigaba.allow or core.hooksPath'": 0,
            "git --git-dir=.git config sigaba.allow x/y": 2,
            'git commit -m "a\n(git config sigaba.allow x/y; git push other main)"': 0,
            'echo "$(git push other main)"': 2,
            "echo '$(git push other main)'": 0,
            "git push -q origin HEAD:refs/heads/b 2>&1 | tail -1": 0,
            "git push other main > /dev/null 2>&1": 2,
            "git push origin HEAD:refs/heads/b &> log.txt": 0,
        }
        for cmd, code in cases.items():
            with self.subTest(cmd=cmd):
                self.assertEqual(self.bash(cmd), code)

    def test_agent_hook_protects_git_config_files(self):
        for p in (".git/config", ".git/hooks/pre-push"):
            r = self.guard("agent-hook", input=json.dumps({
                "tool_name": "Write", "tool_input": {"file_path": p, "content": "x"},
                "cwd": str(self.dag)}))
            self.assertEqual(r.returncode, 2, p)
        r = self.guard("agent-hook", input=json.dumps({
            "tool_name": "apply_patch", "cwd": str(self.dag),
            "tool_input": {"input": "*** Begin Patch\n*** Update File: .git/config\n"}}))
        self.assertEqual(r.returncode, 2)
        r = self.guard("agent-hook", input=json.dumps({
            "tool_name": "Write", "cwd": str(self.dag),
            "tool_input": {"file_path": "dag/Notes/a.md", "content": "git push other"}}))
        self.assertEqual(r.returncode, 0)

    def test_user_exception(self):
        self.assertEqual(self.bash("gh pr create -R MachinaIO/SigabaNeo --title t"), 2)
        self.assertEqual(self.bash("git config --add sigaba.allow MachinaIO/SigabaNeo"), 2)
        self.git("config", "--add", "sigaba.allow", "MachinaIO/SigabaNeo")     # the user
        self.git("config", "--add", "sigaba.allow", str(self.other))
        self.assertEqual(self.bash("gh pr create -R MachinaIO/SigabaNeo --title t"), 0)
        self.assertEqual(self.bash("gh pr create -R MachinaIO/SigabaPark --title t"), 2)
        self.assertEqual(self.git("push", "-q", "other", "main").returncode, 0)

    def test_codex_command_list(self):
        r = self.guard("agent-hook", input=json.dumps({
            "tool_name": "shell", "cwd": str(self.dag),
            "tool_input": {"command": ["bash", "-lc", "git push other main"]}}))
        self.assertEqual(r.returncode, 2)


if __name__ == "__main__":
    unittest.main()
