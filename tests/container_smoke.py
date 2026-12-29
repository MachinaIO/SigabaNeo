"""Check the installed image offline on an independent project and a type-correct false alias."""

from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from pathlib import Path

from prepare_example import ROOT, prepare


def check_context():
    """Ask Docker what COPY would receive, including any ignored local artifacts."""
    expected = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "bin/sigaba",
                "python/Resolve.lean", "python/sigaba_cli.py", "python/sigaba_project.py",
                "python/sigaba_release.py", "python/sigaba_runtime.py",
                "python/sigaba_statement.py", "python/sigaba_verify.py", "python/sigaba_circuit.py",
                "python/sigaba_ledger.py"}
    for lib in ("SigabaNeo", "SigabaNeoDSL", "SigabaNeoStd", "SigabaNeoLatex"):
        expected.add(lib + ".lean")
        expected.update(str(p.relative_to(ROOT)) for p in (ROOT / lib).rglob("*.lean"))
    with tempfile.TemporaryDirectory(prefix="sigaba-context-") as tmp:
        subprocess.run(["docker", "build", "--network=none", "--output", f"type=local,dest={tmp}",
                        "-f", "-", "."], cwd=ROOT, input="FROM scratch\nCOPY . /\n",
                       text=True, check=True, timeout=180)
        files = {str(p.relative_to(tmp)) for p in Path(tmp).rglob("*")
                 if p.is_file() or p.is_symlink()}
        if files != expected:
            raise RuntimeError(f"unexpected Docker context: {sorted(files ^ expected)[:20]}")
        print(f"Docker context matches {len(files)} verifier inputs.", flush=True)


def smoke(image: str, against: Path | None = None):
    with tempfile.TemporaryDirectory(prefix="sigaba-container-") as temp:
        project = prepare(Path(temp) / "Example project", image_path=Path("/core"))
        # These two process-local options allow nested user namespaces and private mounts.
        # Share only the example and, optionally, an independently prepared reference.
        command = [
            "docker", "run", "--rm", "--network", "none", "--read-only",
            "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
            "--security-opt", "seccomp=unconfined", "--security-opt", "apparmor=unconfined",
            "--pids-limit", "256", "--user", "1000:1000",
            "--tmpfs", "/tmp:rw,nosuid,nodev,mode=1777,size=1g",
            "--mount", f"type=bind,source={project},target=/project,readonly",
        ]
        if against is not None:
            reference = against.resolve(strict=True)
            if not reference.is_file():
                raise ValueError("expected the example's reviewed problem snapshot")
            approval = json.loads(reference.read_text())["approvalDigest"]
            command += ["--mount", f"type=bind,source={reference},target=/approved.json,readonly"]
        command.append(image)

        def run(status: int, *args: str) -> dict:
            proc = subprocess.run([*command, *args, "--json"], text=True, capture_output=True,
                                  stdin=subprocess.DEVNULL, timeout=960)
            if proc.returncode != status or len(proc.stdout.splitlines()) != 1:
                raise RuntimeError(f"container exited {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
            result = json.loads(proc.stdout)
            print(json.dumps(result, sort_keys=True), flush=True)
            return result

        doctor = run(0, "doctor")
        if not doctor["ok"] or doctor["core"] != "/core":
            raise RuntimeError("wrong Core installation")
        args = ["verify", "--project", "/project", "--module", "ExampleProject.EchoIdentity",
                "--theorem", "ExampleProject.EchoIdentity"]
        good = run(0, *args)
        if (good["verdict"] != "verified" or good["scope"] != "submission"
                or good["approvedProblemMatched"] is not None
                or "ExampleProject.Lemmas" not in good["replayed"]):
            raise RuntimeError("missing external proof or helper")
        if against is not None:
            matched = run(0, *args, "--against", "/approved.json")
            if (matched["scope"] != "approved_problem" or matched["approvedProblemMatched"] is not True
                    or matched["approvalDigest"] != approval):
                raise RuntimeError("the container did not verify the reviewed example problem")
            for key in ("verdict", "module", "theorem", "problem", "problemModule", "replayed",
                        "axioms", "coreDigest", "verifierDigest", "sourceDigest", "dependencyDigest",
                        "resolvedModulesDigest"):
                if matched[key] != good[key]:
                    raise RuntimeError(f"the two scopes disagree on {key}")

        (project / "ExampleProject/EchoIdentity.lean").write_text("""import ExampleProject.Fixed
namespace ExampleProject
def EchoIdentity.data := true
def EchoIdentity.target : Prop := True
theorem EchoIdentity : EchoIdentity.target := True.intro
end ExampleProject
""")
        bad = run(1, *args)
        if (bad["phase"] != "binding" or bad["verdict"] != "rejected"
                or "expected a closed submission" not in bad["diagnostic"]
                or bad["sourceDigest"] == good["sourceDigest"]):
            raise RuntimeError("the false alias did not reach the independent binding check")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image")
    parser.add_argument("--against", type=Path, help="also check the example snapshot from the host")
    args = parser.parse_args()
    check_context()
    smoke(args.image, args.against)
