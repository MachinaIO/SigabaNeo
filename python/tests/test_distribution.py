"""Test the shipped artifact, its portable content and the standalone verifier."""

from __future__ import annotations

import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "tests"), str(ROOT / "python")]
from prepare_example import FIXTURE, prepare  # noqa: E402
from sigaba_runtime import LIB, VERSION  # noqa: E402

PLUGIN = ROOT / "plugin"
SKILL = PLUGIN / "skills/sigaba"
REFS = {"installation", "problem-authoring", "dsl", "standard-library", "verification"}
HOSTS = ("claude", "codex", "antigravity")
METADATA = {f".{client}-plugin/plugin.json" for client in HOSTS}


def content(directory: Path) -> dict[str, bytes]:
    return {str(f.relative_to(directory)): f.read_bytes()
            for f in directory.rglob("*") if f.is_file()}


def manifest(filename: str) -> dict:
    return json.loads((ROOT / filename).read_text())


def blocks(path: Path, language: str) -> list[str]:
    return re.findall(r"^```" + language + r"\n(.*?)^```$", path.read_text(), re.M | re.S)


class Packaging(unittest.TestCase):
    """Static package checks require Python only. No client or Lean installation is needed."""

    def test_s01_one_entry_point(self):
        files = {"SKILL.md", *(f"references/{ref}.md" for ref in REFS)}
        self.assertEqual(set(content(SKILL)), files)
        self.assertEqual(set(content(PLUGIN)), {
            *METADATA, "README.md", *("skills/sigaba/" + f for f in files)})
        for path in PLUGIN.rglob("*"):
            self.assertFalse(path.is_symlink(), path)
            if path.is_file():
                self.assertFalse(path.stat().st_mode & 0o111, path)
        for location in (ROOT / ".agents/skills", ROOT / ".claude/skills"):
            for p in location.rglob("SKILL.md"):
                self.assertFalse(p.parent.name.startswith("sigaba"), p)
                self.assertNotRegex(p.read_text(), r"(?m)^name:\s*sigaba\b")
        self.assertEqual(list(PLUGIN.rglob("SKILL.md")), [SKILL / "SKILL.md"])

    def test_s02_portable_copy(self):
        with tempfile.TemporaryDirectory() as tmp:
            copy = shutil.copytree(SKILL, Path(tmp) / "sigaba")
            entry = (copy / "SKILL.md").read_text()
            # A deliberately small, portable subset of YAML. No host tags or templates.
            start, header, body = entry.split("---\n", 2)
            self.assertEqual(start, "")
            rows = header.strip().splitlines()
            self.assertEqual(len(rows), 2)
            for row in rows:
                self.assertRegex(row, r"^[a-z]+: [a-zA-Z][a-zA-Z0-9 .,-]*$")
            meta = dict(row.split(": ", 1) for row in rows)
            self.assertEqual(meta["name"], copy.name)
            self.assertIn("SigabaNeo", meta["description"])
            self.assertLess(len(body.split()), 250)
            links = r"\[[^]]+\]\(([^)]+)\)"
            self.assertEqual(set(re.findall(links, body)), {f"references/{n}.md" for n in REFS})
            for file in copy.rglob("*.md"):
                text = file.read_text()
                for link in re.findall(links, text):
                    target = (file.parent / link).resolve(strict=True)
                    self.assertTrue(target.is_relative_to(copy) and target.is_file(), link)
                self.assertNotRegex(text, r"/home/|/Users/|~/\.|\$\{?(?:CLAUDE|CODEX|AGY)|/plugin ")

    def test_s03_discovery_paths_and_versions(self):
        descriptions = set()
        for host in HOSTS:
            package = manifest(f"plugin/.{host}-plugin/plugin.json")
            self.assertEqual((package["name"], package["version"]), ("sigaba-neo", VERSION))
            descriptions.add(package["description"])
            self.assertIn("Lean", package["description"])
            skill_dir = PLUGIN / package.get("skills", "skills")
            self.assertEqual(skill_dir.resolve(), SKILL.parent)
            self.assertEqual(list(skill_dir.glob("*/SKILL.md")), [SKILL / "SKILL.md"])
            if host == "codex":
                self.assertEqual(package["interface"]["longDescription"], package["description"])
                self.assertEqual(package["skills"], "./skills/")
                self.assertEqual(package["interface"]["capabilities"], ["Read"])
        self.assertEqual(len(descriptions), 1)
        for filename in (".claude-plugin/marketplace.json", ".agents/plugins/marketplace.json"):
            market = manifest(filename)
            self.assertEqual(market["name"], "sigaba-neo")
            entry, = [item for item in market["plugins"] if item["name"] == "sigaba-neo"]
            source = entry["source"]
            if isinstance(source, dict):
                self.assertEqual(source["source"], "local")
                source = source["path"]
            self.assertEqual(source, "./plugin")
            self.assertEqual((ROOT / source).resolve(), PLUGIN)
            if "version" in entry:
                self.assertEqual(entry["version"], VERSION)
            if "description" in entry:
                self.assertIn(entry["description"], descriptions)

    def test_s05_guidance_and_prompts(self):
        items = list(content(SKILL).values())
        for path in METADATA:
            package = manifest("plugin/" + path)
            if "interface" in package:
                self.assertTrue(package["interface"]["defaultPrompt"])
            if "antigravity" in path:
                self.assertTrue(package["suggestedPrompts"])
            self.assertFalse({"hooks", "mcpServers", "commands", "agents"} & set(package))
            items.append(json.dumps(package).encode())
        for text in items:
            self.assertNotRegex(text.decode(), r"(?i)\b(?:DAG|workers?|orchestrat\w*|automerge|"
                                r"sub-?agents?|providers?|dispatch|polling|budgets?)\b|"
                                r"skills sync|sigaba-(?:research|problem-author|dag)")
        for snippet, filename in zip(blocks(SKILL / "references/dsl.md", "lean"),
                                  ["Spec", "Result"], strict=True):
            self.assertEqual(snippet, (FIXTURE / f"ExampleProject/{filename}.lean").read_text())
        self.assertEqual(len(blocks(SKILL / "references/verification.md", "json")), 2)


class Presence(unittest.TestCase):
    """Use an independent installation with no plugin, then add exactly the packaged files."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="sigaba-plugin-")
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)

    def test_s04_lean_examples(self):
        project = prepare(self.base / "Example project")
        subprocess.run(["lake", "build"], cwd=project, check=True,
                       stdout=subprocess.DEVNULL, timeout=900)
        review, = blocks(SKILL / "references/dsl.md", "sh")
        self.assertTrue(review.startswith("lake env lean --stdin <<'LEAN'\n"))
        snippet, = blocks(SKILL / "references/standard-library.md", "lean")
        for example in (review.split("\n", 1)[1].removesuffix("LEAN\n"), snippet):
            with self.subTest(example=example):
                result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=project,
                                        text=True, capture_output=True, input=example, timeout=300)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def installation(self):
        core = self.base / "core"
        for file in ("lake-manifest.json", "lean-toolchain", "lakefile.toml", "bin/sigaba",
                     "python/Resolve.lean", "python/sigaba_cli.py", "python/sigaba_project.py",
                     "python/sigaba_runtime.py", "python/sigaba_statement.py",
                     "python/sigaba_verify.py", "python/sigaba_release.py"):
            (core / file).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / file, core / file)
        for lib in ("SigabaNeo", "SigabaNeoDSL", "SigabaNeoStd"):
            shutil.copy2(ROOT / f"{lib}.lean", core)
            shutil.copytree(ROOT / lib, core / lib)
        shutil.copytree(ROOT / LIB, core / LIB)
        packages = core / ".lake/packages"
        packages.mkdir()
        for pin in manifest("lake-manifest.json")["packages"]:
            name = pin["name"].strip("«»")
            source = ROOT / ".lake/packages" / name
            if name == "Cli":
                shutil.copytree(source, packages / name)
            else:
                (packages / name).symlink_to(source.resolve())
        home = self.base / "empty home"
        home.mkdir()
        env = dict(HOME=str(home), PATH=f"{core}/bin:/usr/bin:/bin", LANG="C.UTF-8",
                   ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
        return core, env

    def test_v06_installed_pins(self):
        # No remote or clone. The clean disposable Git installation supplies the locked revision.
        core, env = self.installation()

        def git(*args):
            return subprocess.check_output(
                ["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 *args], cwd=core, env=env, text=True).strip()

        git("init", "-q", "--template=")
        git("add", "--", *(p.name for p in core.iterdir() if not p.name.startswith(".")))
        git("commit", "-qm", "Local installation")
        revision = git("rev-parse", "HEAD")
        project = prepare(self.base / "ExampleProject", core)
        url = "https://github.com/MachinaIO/SigabaNeo.git"
        config = project / "lakefile.toml"
        config.write_text(config.read_text().replace('path = ' + json.dumps(str(core)),
                                                     f'git = "{url}"\nrev = "{revision}"'))
        lock = project / "lake-manifest.json"
        data = json.loads(lock.read_text())
        entry = data["packages"][0]
        del entry["dir"]
        entry.update(type="git", url=url, rev=revision, inputRev=revision, subDir=None)
        lock.write_text(json.dumps(data))

        def check(expected):
            p = subprocess.run(["sigaba", "verify", "--module", "ExampleProject.Result",
                                "--theorem", "ExampleProject.result", "--json"],
                               cwd=project, env=env, text=True, capture_output=True, timeout=960)
            self.assertEqual(p.returncode, expected, p.stdout + p.stderr)
            return json.loads(p.stdout)

        good = check(0)
        self.assertEqual((good["coreRevision"], good["verdict"]), (revision, "verified"))
        self.assertFalse((project / ".lake/packages/SigabaNeo").exists())
        # Keep the entry modules, break only a transitive import in this disposable copy.
        leaf = core / LIB / "SigabaNeo/Trusted/Primitive.olean"
        saved = leaf.rename(leaf.with_suffix(".saved"))
        try:
            doctor = subprocess.run(["sigaba", "doctor", "--json"], cwd=project, env=env,
                                    text=True, capture_output=True, timeout=120)
            self.assertEqual(doctor.returncode, 2, doctor.stdout + doctor.stderr)
            for missing in (json.loads(doctor.stdout), check(2)):
                self.assertEqual((missing["phase"], missing["verdict"]), ("dependencies", "error"))
                self.assertIn("Primitive.olean", missing["diagnostic"])
        finally:
            saved.rename(leaf)
        library = core / "SigabaNeo.lean"
        original = library.read_bytes()
        library.write_bytes(original + b"\n-- uncommitted\n")
        self.assertIn("clean library sources", check(2)["diagnostic"])
        library.write_bytes(original)
        dependency = core / ".lake/packages/Cli/lakefile.toml"
        with dependency.open("a") as f:
            f.write("\n# wrong checkout\n")
        bad = check(2)
        self.assertEqual((bad["phase"], bad["verdict"]), ("dependencies", "error"))
        self.assertIn("modified sources in pinned dependency Cli", bad["diagnostic"])

    def test_s04_same_verifier(self):
        core, env = self.installation()
        project = prepare(self.base / "ExampleProject", core)
        before = content(project)
        guide = SKILL / "references/verification.md"
        verify, snapshot, approved = blocks(guide, "sh")
        instructions, = blocks(SKILL / "SKILL.md", "sh")
        self.assertEqual(instructions, "lake build\n" + verify)

        def run(text):
            args = shlex.split(text.replace("\\\n", " "))
            self.assertEqual(args[0], "sigaba")
            args = [a.replace("$work", str(self.base)) for a in args]
            proc = subprocess.run(args, env=env, cwd=project, text=True, capture_output=True,
                                  stdin=subprocess.DEVNULL, timeout=960)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertEqual(len(proc.stdout.splitlines()), 1)
            return json.loads(proc.stdout)

        self.assertFalse((core / "plugin").exists())
        reference = run(snapshot)
        self.assertEqual(reference["verdict"], "checked_problem")
        first = [run(verify), run(approved)]
        self.assertEqual(first[1]["approvalDigest"], reference["approvalDigest"])
        for result, fields in zip(first, blocks(guide, "json"), strict=True):
            for key, val in json.loads(fields).items():
                self.assertEqual(result[key], val)
        shutil.copytree(PLUGIN, core / "plugin")
        self.assertEqual(content(core / "plugin"), content(PLUGIN))
        self.assertEqual(content(project), before)
        self.assertEqual(first, [run(verify), run(approved)])
        self.assertEqual(content(project), before)
        self.assertEqual(list(Path(env["HOME"]).iterdir()), [])


if __name__ == "__main__":
    unittest.main()
