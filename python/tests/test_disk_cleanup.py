"""Nothing the harness creates for one run should stay on disk: temporary verification
workspaces are removed, and `sigaba gc` / `sigaba install` prune superseded releases."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

import dag_verify as V  # noqa: E402

LAUNCHER = ROOT / "plugin" / "scripts" / "sigaba"


class TemporaryWorkspace(unittest.TestCase):
    def run_main(self, args: list[str], fail: bool) -> Path:
        seen: list[Path] = []

        def fake(a, work):
            seen.append(work)
            (work / ".lake" / "build").mkdir(parents=True)
            if fail:
                raise RuntimeError("build failed")
            return 0

        old = (V._verify, V._semantic)
        V._verify = V._semantic = fake
        try:
            if fail:
                with self.assertRaises(RuntimeError):
                    V.main(args)
            else:
                self.assertEqual(V.main(args), 0)
        finally:
            V._verify, V._semantic = old
        return seen[0]

    def test_removed_after_success_and_failure(self):
        with tempfile.TemporaryDirectory() as d:
            for fail in (False, True):
                work = self.run_main(["verify", "--dag", d, "--new", d, "--out", "-"], fail)
                self.assertFalse(work.exists())
            work = self.run_main(["semantic", "--dag", d, "dag/Definitions/Def_X.lean"], False)
            self.assertFalse(work.exists())

    def test_given_workdir_is_kept(self):
        with tempfile.TemporaryDirectory() as d:
            ws = Path(d) / "ws"
            work = self.run_main(["verify", "--dag", d, "--new", d, "--out", "-",
                                  "--workdir", str(ws)], False)
            self.assertEqual(work, ws)
            self.assertTrue(ws.exists())


class LauncherGc(unittest.TestCase):
    def gc(self, home: Path) -> dict:
        env = {**os.environ, "SIGABA_HOME": str(home), "SIGABA_CORE": "/nonexistent"}
        r = subprocess.run([sys.executable, str(LAUNCHER), "gc"], env=env, text=True,
                           capture_output=True, check=True)
        return json.loads(r.stdout)

    def setup_home(self, home: Path, controller: bool) -> None:
        rel = home / "releases"
        for name, age in (("old", 3), ("cur", 1), ("newer", 0)):
            (rel / name / "python").mkdir(parents=True)
            t = (rel / name).stat().st_mtime - age * 86400
            os.utime(rel / name, (t, t))
        if controller:
            (rel / "cur" / "python" / "research").mkdir()
            t = (rel / "cur").stat().st_mtime - 86400
            os.utime(rel / "cur", (t, t))
        (rel / ".staging").mkdir()
        (rel / "alias").symlink_to(rel / "cur")
        (home / "core").symlink_to(rel / "cur")
        (home / "state" / "tasks").mkdir(parents=True)
        (home / "worktrees").mkdir()

    def test_prunes_older_releases_only(self):
        with tempfile.TemporaryDirectory() as d:
            home = Path(d)
            self.setup_home(home, controller=False)
            self.gc(home)
            self.assertEqual(sorted(p.name for p in (home / "releases").iterdir()),
                             ["alias", "cur", "newer"])
            self.assertFalse((home / "state").exists())
            self.assertTrue((home / "worktrees").exists())

    def test_old_controller_caches_kept_while_in_use(self):
        with tempfile.TemporaryDirectory() as d:
            home = Path(d)
            self.setup_home(home, controller=True)
            self.gc(home)
            self.assertTrue((home / "state" / "tasks").exists())
            self.assertFalse((home / "releases" / "old").exists())


if __name__ == "__main__":
    unittest.main()
