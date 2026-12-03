"""Tests for tools/agent-env. Run: python3 -m unittest tools/test_agent_env.py

Each test uses its own HOME and a fake `gh`; git talks to a local HTTP server that records the
credentials it is sent, so nothing reaches GitHub.
"""
import base64
import http.server
import os
import subprocess
import tempfile
import threading
import unittest
from pathlib import Path

AGENT_ENV = Path(__file__).resolve().parent / "agent-env"

FAKE_GH = """#!/bin/sh
# A stand-in for gh: the login is the token in $GH_CONFIG_DIR/hosts.yml.
tok=$(sed -n 's/.*oauth_token: //p' "$GH_CONFIG_DIR/hosts.yml" 2>/dev/null)
[ -n "$GH_TOKEN" ] && tok=$GH_TOKEN
case "$1 $2" in
  "api user") echo alice ;;
  "api repos/"*) echo true ;;
  "api user/repos"*) ;;
  "auth git-credential") cat >/dev/null; echo username=x-access-token; echo "password=$tok" ;;
  *) echo "fake gh: $*" >&2; exit 1 ;;
esac
"""


class Recorder(http.server.BaseHTTPRequestHandler):
    seen: list = []

    def do_GET(self):
        auth = self.headers.get("Authorization")
        if auth:
            Recorder.seen.append(base64.b64decode(auth.split()[1]).decode())
            self.send_response(403)
        else:
            self.send_response(401)
            self.send_header("WWW-Authenticate", 'Basic realm="x"')
        self.end_headers()

    def log_message(self, *a):
        pass


class AgentEnvTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        t = Path(self.tmp.name)
        self.home = t / "home"
        self.home.mkdir()
        bin_ = t / "bin"
        bin_.mkdir()
        (bin_ / "gh").write_text(FAKE_GH)
        (bin_ / "gh").chmod(0o755)
        # Your own configuration: a helper that hands out a broad credential.
        (self.home / ".gitconfig").write_text(
            '[credential]\n\thelper = "!f(){ echo username=me; echo password=BROAD; }; f"\n'
            '[user]\n\tname = Me\n')
        self.env = {k: v for k, v in os.environ.items() if not k.startswith(("GIT_", "GH_"))}
        self.env.update(HOME=str(self.home), PATH=f"{bin_}:{os.environ['PATH']}",
                        GIT_CONFIG_NOSYSTEM="1", GH_TOKEN="BROAD_ENV",
                        SSH_AUTH_SOCK="/tmp/agent.sock", GIT_TERMINAL_PROMPT="0")
        r = self.run_env("--setup", "alice/dag", input="SCOPED\n")
        self.assertEqual(r.returncode, 0, r.stderr + r.stdout)

    def tearDown(self):
        self.tmp.cleanup()

    def run_env(self, *args, input=None):
        return subprocess.run([str(AGENT_ENV), *args], env=self.env, input=input,
                              capture_output=True, text=True)

    def test_files_are_private(self):
        hosts = self.home / ".config/sigaba/agent-env/alice__dag/gh/hosts.yml"
        self.assertEqual(hosts.stat().st_mode & 0o077, 0)
        self.assertIn("oauth_token: SCOPED", hosts.read_text())

    def test_git_sends_only_the_dag_token(self):
        Recorder.seen = []
        srv = http.server.HTTPServer(("127.0.0.1", 0), Recorder)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        try:
            url = f"http://127.0.0.1:{srv.server_port}/o/r.git"
            subprocess.run(["git", "ls-remote", url], env=self.env, capture_output=True)
            self.assertIn("me:BROAD", Recorder.seen)          # outside: your own helper
            Recorder.seen = []
            self.run_env("alice/dag", "git", "ls-remote", url)
            self.assertEqual(Recorder.seen, ["x-access-token:SCOPED"])
        finally:
            srv.shutdown()
            srv.server_close()

    def test_environment_inside(self):
        r = self.run_env("alice/dag", "sh", "-c",
                         'echo "${GH_TOKEN-unset} ${SSH_AUTH_SOCK-unset} $SIGABA_REPO";'
                         "git config user.name;"
                         "git ls-remote --get-url git@github.com:o/r.git;"
                         "gh auth git-credential </dev/null | grep password")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout.splitlines(), [
            "unset unset alice/dag", "Me", "https://github.com/o/r.git", "password=SCOPED"])

    def test_unknown_repository(self):
        r = self.run_env("alice/other", "true")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("--setup alice/other", r.stderr)


if __name__ == "__main__":
    unittest.main()
