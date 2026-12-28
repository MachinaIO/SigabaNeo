"""Private regression adapter for generic claims with explicit, named hypotheses.

Project verification has a separate entry point and never calls the hypothesis-based checker.
"""

from __future__ import annotations

if __name__ == "__main__":
    import sys
    print("The old claim client was removed. Use sigaba verify. See docs/MIGRATION.md.",
          file=sys.stderr)
    raise SystemExit(2)

import json
import os
import shutil
import stat
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

from sigaba_release import imports_of
from sigaba_runtime import CORE, package_name, read_regular, toolchain_root


@dataclass
class Claim:
    dir: Path
    target: str
    hypotheses: list[str]
    definitions: dict[str, str]

    @staticmethod
    def load(d: Path) -> "Claim":
        claim = json.loads((d / "claim.json").read_text())
        definitions = {p.stem[4:]: p.read_text()
                       for p in sorted((d / "Definitions").glob("Def_*.lean"))}
        if not definitions:
            raise ValueError(f"no Definitions/Def_*.lean in {d}")
        return Claim(d.resolve(), claim["target"], claim.get("hypotheses", []), definitions)


def sandbox_prefix(workdir: Path, read_only: list[Path], visible: list[Path] = (),
                   env: dict[str, str] | None = None) -> list[str]:
    """The generic fixtures run an entire Lake sub-build with its own private procfs."""
    bwrap = shutil.which("bwrap")
    if bwrap is None:
        raise RuntimeError("the generic claim tests require bubblewrap")
    install = toolchain_root((CORE / "lean-toolchain").read_text().strip())
    # cslib-frontier explicitly enables Lake's artifact cache. If Lake cannot see its
    # provisioned artifacts it tries to chmod the read-only dependency outputs.
    cache = install / "lake/cache"
    args = [bwrap, "--unshare-all", "--die-with-parent", "--new-session", "--clearenv",
            "--ro-bind", "/usr/bin", "/usr/bin", "--ro-bind", "/usr/lib", "/usr/lib",
            "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]
    for top in ("/bin", "/lib", "/lib64", "/usr/lib64", "/etc/ld.so.cache"):
        path = Path(top)
        if path.is_symlink():
            args += ["--symlink", os.readlink(path), top]
        elif path.exists():
            args += ["--ro-bind", top, top]
    trees = [install / "bin", install / "lib", cache, CORE / "lakefile.toml", CORE / "lean-toolchain",
             CORE / "lake-manifest.json", CORE / ".lake/build", CORE / ".lake/config"]
    for lib in ("SigabaNeo", "SigabaNeoDSL", "SigabaNeoStd", "SigabaNeoLatex"):
        trees.extend([CORE / lib, CORE / (lib + ".lean")])
    manifest = json.loads((CORE / "lake-manifest.json").read_text())
    for dep in manifest["packages"]:
        path = CORE / ".lake/packages" / package_name(dep)
        trees.append(path)
        if path.resolve() != path:
            trees.append(path.resolve())
    for p in [*trees, *visible]:
        if p.exists():
            args += ["--ro-bind", str(p), str(p)]
    args += ["--bind", str(workdir), str(workdir)]
    for p in read_only:
        args += ["--ro-bind", str(p), str(p)]
    settings = {"PATH": f"{install}/bin:/usr/bin:/bin", "HOME": "/tmp",
                "LAKE_CACHE_DIR": str(cache), "LAKE_NO_CACHE": "true",
                "LEAN_NUM_THREADS": "2", "LANG": "C.UTF-8", "GIT_ALLOW_PROTOCOL": "",
                "GIT_TERMINAL_PROMPT": "0", **(env or {})}
    for key, value in settings.items():
        args += ["--setenv", key, value]
    return args + ["--chdir", str(workdir), "--"]


_TRUSTED_LEAN: tuple[str, str] | None = None


def trusted_lean() -> tuple[str, str]:
    """The Lean executable and module search path of this checkout's core: computed by Lake in the
    core itself, never in a workspace a proof was built in. The core's packages come first."""
    global _TRUSTED_LEAN
    if _TRUSTED_LEAN is None:
        env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
        r = subprocess.run(["lake", "env", "sh", "-c", 'command -v lean; printf "%s" "$LEAN_PATH"'],
                           cwd=CORE, env=env, text=True, capture_output=True)
        lines = r.stdout.splitlines()
        if r.returncode != 0 or len(lines) < 2 or not Path(lines[0]).is_file():
            raise SystemExit(f"cannot locate the core's Lean: {r.stderr[-1000:]}")
        _TRUSTED_LEAN = (lines[0], lines[1])
    return _TRUSTED_LEAN


def real_tree(base: Path, *parts: str) -> Path | None:
    """`base/parts…` if every component below `base` is a directory and none is a symbolic link
    (checked with lstat, so nothing is followed); None otherwise. Used once no process of a build
    is left, so nothing can change the tree in between."""
    p = base
    for part in parts:
        p = p / part
        try:
            if not stat.S_ISDIR(os.lstat(p).st_mode):
                return None
        except OSError:
            return None
    return p


def export_outputs(src: Path, dst: Path, roots: list[str], skip: set[str] = frozenset()) -> None:
    """Copy the build outputs of the workspace's own modules (the roots `roots`) as regular files:
    no symbolic link is followed or copied, nothing outside those roots is taken, and nothing of
    the modules `skip` (`Definitions/Def_X`, by path without extension) nor anything already in
    `dst` is overwritten."""
    for root in roots:
        for p in src.glob(f"{root}.*"):
            if p.is_file() and not p.is_symlink():
                shutil.copyfile(p, dst / p.name)
        top = src / root
        if top.is_symlink() or not top.is_dir():
            continue
        for d, dirs, names in os.walk(top, followlinks=False):
            dirs[:] = [x for x in dirs if not (Path(d) / x).is_symlink()]
            for n in names:
                p = Path(d) / n
                rel = p.relative_to(src)
                if str(rel.parent / rel.name.split(".")[0]) in skip:
                    continue
                if p.is_file() and not p.is_symlink():
                    out = dst / rel
                    if out.exists():
                        continue
                    out.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(p, out)


def verify(parent: Path, claim: Claim, files: dict[str, str], module: str = "Claim",
           theorem: str = "Claim.proof", keep: bool = False) -> dict:
    """Lay the claim's definition files and `files` out in a Lake workspace that requires the core,
    build `module`, and run the trusted `#sigaba_neo_check` on `claim.dir`. Returns its result, with
    its printed report as `report`.

    Every call builds in a new directory under `parent` and checks in another, both created here
    and removed afterwards (unless `keep`, which leaves the workspace's path in `workspace`):
    nothing a build left behind is ever reused or touched by the unsandboxed setup.

    Building runs the files' code, so it happens in a sandbox (`sandbox_prefix`), in two steps: the
    claim's definitions first, then, with their sources and build outputs read only, everything
    else.

    The check runs in separate isolation when no process of the builds is left. Nothing of the
    workspace's configuration is used: in the second directory, which holds only copies of the
    build outputs of the workspace's own modules, with the core's Lean executable and search path
    (the core's packages first, so that no built module can stand in for one of theirs). Its report
    counts only if it exits normally."""
    parent = parent.resolve()
    for a, b in ((parent, claim.dir), (claim.dir, parent), (parent, CORE), (CORE, parent)):
        if a == b or a in b.parents:
            raise SystemExit(f"the work directory {parent} may not contain or be inside {b}")
    parent.mkdir(parents=True, exist_ok=True)
    workdir = checkdir = None
    try:
        workdir = Path(tempfile.mkdtemp(prefix="build-", dir=parent))
        checkdir = Path(tempfile.mkdtemp(prefix="check-", dir=parent))
        r = _verify_in(workdir, checkdir, claim, files, module, theorem)
        return {**r, "workspace": str(workdir)} if keep else r
    finally:
        if checkdir is not None:
            shutil.rmtree(checkdir, ignore_errors=True)
        if workdir is not None and not keep:
            shutil.rmtree(workdir, ignore_errors=True)


def _verify_in(workdir: Path, checkdir: Path, claim: Claim, files: dict[str, str], module: str,
               theorem: str) -> dict:
    """`verify` in two fresh directories: `workdir` to build in, `checkdir` to check in."""
    files = {**files, **{f"Definitions/Def_{n}.lean": t for n, t in claim.definitions.items()}}
    for rel in files:
        path = Path(rel)
        if (path.is_absolute() or path.suffix != ".lean"
                or not all(part.replace("'", "_").isidentifier()
                           for part in path.with_suffix("").parts)):
            raise ValueError(f"unsafe fixture path {rel}")
    libs = sorted({f.split("/")[0].removesuffix(".lean") for f in files})
    (workdir / "lakefile.toml").write_text(
        f'name = "check"\n\n[[require]]\nname = "SigabaNeo"\npath = {json.dumps(str(CORE))}\n' +
        "".join(f'\n[[lean_lib]]\nname = "{lib}"\n' for lib in libs))
    manifest = json.loads((CORE / "lake-manifest.json").read_text())
    manifest.update(name="check", packages=[
        {"type": "path", "scope": "", "name": "SigabaNeo", "manifestFile": "lake-manifest.json",
         "inherited": False, "dir": str(CORE), "configFile": "lakefile.toml"},
        *[dict(p, inherited=True) for p in manifest["packages"]]])
    (workdir / "lake-manifest.json").write_text(json.dumps(manifest, indent=1))
    (workdir / "lean-toolchain").write_text((CORE / "lean-toolchain").read_text())
    (workdir / ".lake" / "packages").mkdir(parents=True, exist_ok=True)
    for dep in manifest["packages"][1:]:
        name = package_name(dep)
        (workdir / ".lake/packages" / name).symlink_to((CORE / ".lake/packages" / name).resolve())
    for rel, text in files.items():
        (workdir / rel).parent.mkdir(parents=True, exist_ok=True)
        (workdir / rel).write_text(text)
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}

    def run(*a: str, ro: list[Path] | None = None, **k):
        prefix = sandbox_prefix(workdir, ro or [])
        return subprocess.run([*prefix, *a], cwd=workdir, env=env, text=True, capture_output=True,
                              **k)

    def failed(b) -> dict:
        errs = [l for l in (b.stdout + b.stderr).splitlines() if l.startswith("error")]
        return {"verdict": "rejected", "report": "the build failed:\n" + "\n".join(errs[:30] or
                                                 (b.stdout + b.stderr).splitlines()[-30:])}

    # Validate imports between the fixed definitions before building the proof.
    for n, text in claim.definitions.items():
        for m in imports_of(text):
            if m.startswith("Definitions.") and m.removeprefix("Definitions.Def_") not in \
                    claim.definitions:
                return {"verdict": "rejected", "report": f"the claim's definition {n} imports {m}, "
                        "which is not one of the claim's definitions"}
    sources = [workdir / "Definitions" / f"Def_{n}.lean" for n in sorted(claim.definitions)]  # noqa
    config = [workdir / "lakefile.toml", workdir / "lake-manifest.json", workdir / "lean-toolchain",
              workdir / ".lake" / "packages", *sources]
    defs = [f"Definitions.Def_{n}" for n in sorted(claim.definitions)]
    b = run("lake", "build", *defs, ro=config)
    if b.returncode != 0:
        return failed(b)
    # The claim's definitions are taken now, from the first step, which ran only the submitter's
    # files: their build outputs and their sources (from the claim itself). Nothing the second step
    # leaves under their names is ever used.
    own = {f"Def_{n}" for n in claim.definitions}
    outputs = checkdir / ".lake" / "build" / "lib" / "lean"
    (outputs / "Definitions").mkdir(parents=True)
    defs_dir = real_tree(workdir, ".lake", "build", "lib", "lean", "Definitions")
    if defs_dir is None:
        return {"verdict": "rejected", "report": "the build outputs are not plain directories"}
    for p in defs_dir.iterdir():
        if p.name.split(".")[0] in own and p.is_file() and not p.is_symlink():
            shutil.copyfile(p, outputs / "Definitions" / p.name)
    (checkdir / "Definitions").mkdir()
    for n, text in claim.definitions.items():   # the check compares them with the claim's files
        (checkdir / "Definitions" / f"Def_{n}.lean").write_text(text)
    protected = sorted(p for p in (workdir / ".lake" / "build").rglob("*")
                       if p.is_file() and p.parent.name == "Definitions" and
                       p.name.split(".")[0] in own)
    b = run("lake", "build", module, ro=config + protected)
    if b.returncode != 0:
        return failed(b)
    # The check: the fresh directory, copies of the workspace's own other outputs, the core's Lean.
    built = real_tree(workdir, ".lake", "build", "lib", "lean")   # the build may have replaced
    if built is None:                                              # any part of the path
        return {"verdict": "rejected", "report": "the build outputs are not plain directories"}
    export_outputs(built, outputs, libs, skip={f"Definitions/{d}" for d in own})
    # The check loads build outputs the proof's code could have written: it runs in a sandbox of
    # its own too (it sees the claim, read only, and writes only its directory), so that a
    # malformed file cannot reach the host. Its verdict still rests on Lean's loader reading those
    # files faithfully (docs/DESIGN.md).
    lean, path = trusted_lean()
    lean_path = path + os.pathsep + str(outputs)
    prefix = sandbox_prefix(checkdir, [], visible=[claim.dir], env={"LEAN_PATH": lean_path})
    r = subprocess.run([*prefix, lean, "--stdin"], cwd=checkdir, text=True, capture_output=True,
                       env={**env, "LEAN_PATH": lean_path}, input=(
        "import SigabaNeo.Trusted.Claim\n"
        f"#sigaba_neo_check {json.dumps(str(claim.dir))} {json.dumps(module)} {json.dumps(theorem)}\n"))
    result = read_regular(checkdir / "result.json") if r.returncode == 0 else None
    if result is None:
        return {"verdict": "rejected", "report": (r.stdout + r.stderr)[-3000:]}
    try:
        out = json.loads(result)
    except ValueError:
        return {"verdict": "rejected", "report": "the check's result is not JSON"}
    if not isinstance(out, dict):
        return {"verdict": "rejected", "report": "the check's result is not an object"}
    return {**out, "report": r.stdout.strip()}


def dev(claim_dir: Path) -> None:
    """Make the claim directory a Lake project that requires the core (paths relative to it)."""
    d = claim_dir.resolve()
    rel = os.path.relpath(CORE, d)
    (d / "lakefile.toml").write_text(
        f'name = "claim"\npackagesDir = {json.dumps(rel + "/.lake/packages")}\n\n'
        f'[[require]]\nname = "SigabaNeo"\npath = {json.dumps(rel)}\n\n'
        '[[lean_lib]]\nname = "Definitions"\n\n'
        '[[lean_lib]]\nname = "Solution"\n')
    manifest = json.loads((CORE / "lake-manifest.json").read_text())
    manifest.update(name="claim", packagesDir=rel + "/.lake/packages", packages=[
        {"type": "path", "scope": "", "name": "SigabaNeo", "manifestFile": "lake-manifest.json",
         "inherited": False, "dir": rel, "configFile": "lakefile.toml"},
        *[dict(p, inherited=True) for p in manifest["packages"]]])
    (d / "lake-manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    (d / "lean-toolchain").write_text((CORE / "lean-toolchain").read_text())
