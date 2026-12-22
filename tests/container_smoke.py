"""Check the installed image offline on an independent project and a type-correct false alias."""

from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from pathlib import Path

from prepare_example import prepare


def smoke(image: str):
    with tempfile.TemporaryDirectory(prefix="sigaba-container-") as temp:
        project = prepare(Path(temp) / "Example project", image_path=Path("/core"))
        # These two process-local options allow nested user namespaces and private mounts.
        # Keep the image unprivileged, offline and read-only. Share only the example.
        command = [
            "docker", "run", "--rm", "--network", "none", "--read-only",
            "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
            "--security-opt", "seccomp=unconfined", "--security-opt", "apparmor=unconfined",
            "--pids-limit", "256", "--user", "1000:1000",
            "--tmpfs", "/tmp:rw,nosuid,nodev,mode=1777,size=1g",
            "--mount", f"type=bind,source={project},target=/project,readonly", image,
        ]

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
        args = ["verify", "--project", "/project", "--module", "ExampleProject.Result",
                "--theorem", "ExampleProject.result"]
        good = run(0, *args)
        if (good["verdict"] != "verified" or good["scope"] != "submission"
                or "ExampleProject.Lemmas" not in good["replayed"]):
            raise RuntimeError("missing external proof or helper")
        (project / "ExampleProject/Result.lean").write_text("""import ExampleProject.Spec
namespace ExampleProject
def result.data := true
def result.target : Prop := True
theorem result : result.target := True.intro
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
    smoke(parser.parse_args().image)
