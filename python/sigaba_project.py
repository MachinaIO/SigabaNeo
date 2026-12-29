"""Stage ordinary Lake sources, resolve imports with Lake and compile only the requested closure."""

from __future__ import annotations

import json
import os
import re
import shutil
import stat
from concurrent.futures import ThreadPoolExecutor, as_completed
from graphlib import TopologicalSorter
from pathlib import Path

from sigaba_runtime import (CORE, LIB, Failure, Runtime, _git, digest, fingerprint, package_name,
                            read_object, read_regular)

MAX_SOURCE = 8 << 20
MAX_TOTAL = 96 << 20
CONFIGS = ("lakefile.toml", "lakefile.lean")
CORE_URLS = {"https://github.com/MachinaIO/SigabaNeo", "https://github.com/MachinaIO/Sigaba-Neo"}


def _is_lean_segment(s: str) -> bool:
    if not s or not (s[0].isalpha() or s[0] == "_"):
        return False
    return all(
        ch.isalnum() or ch in "_'!?"
        or 0x2070 <= ord(ch) <= 0x209F
        or 0x1D62 <= ord(ch) <= 0x1D6A
        or ord(ch) in (0x00B2, 0x00B3, 0x00B9)
        for ch in s[1:]
    )


def module_name(value: str) -> str:
    if (not isinstance(value, str) or not value
            or not all(_is_lean_segment(s) and "!" not in s and "?" not in s
                       for s in value.split("."))):
        raise Failure("selection", f"invalid or unsupported Lean module name: {value!r}")
    return value


def lean_name(value: str) -> str:
    if not isinstance(value, str) or not value or not all(_is_lean_segment(s) for s in value.split(".")):
        raise Failure("selection", f"invalid or unsupported Lean name: {value!r}")
    return value


def module_file(name: str) -> Path:
    return Path(*module_name(name).split(".")).with_suffix(".lean")


def configuration(root: Path) -> str:
    files = [name for name in CONFIGS if (root / name).is_file()]
    if len(files) != 1:
        why = "ambiguous Lake configuration" if files else "no Lake configuration"
        raise Failure("project", f"{why} in {root}, expected one lakefile.toml or lakefile.lean")
    return files[0]


def select_project(directory: Path | None) -> Path:
    if directory is not None:
        root = directory.resolve()
        configuration(root)
        return root
    cwd = Path.cwd()
    for root in (cwd, *cwd.parents):
        if any((root / name).exists() for name in CONFIGS):
            configuration(root)
            return root
    raise Failure("project", "no enclosing Lake package, specify --project DIR")


def submission_project(project: Path | None, module: str) -> Path | None:
    """Use installed examples only when no other project was explicitly selected."""
    if module.startswith(("SigabaNeoStd.", "SigabaNeoDSL.")) and (
            project is None or project.resolve() == CORE):
        if not (CORE / LIB / module_file(module).with_suffix(".olean")).is_file():
            raise Failure("selection", f"build the Core example first: lake build {module}")
        return None
    return select_project(project)


def source_text(path: Path) -> str:
    text = read_regular(path, MAX_SOURCE)
    if text is None:
        raise Failure("source", f"missing, unsafe or oversized source: {path}")
    return text


def _pin(entry: dict) -> dict:
    return {k: entry.get(k) for k in ("type", "url", "rev", "subDir", "configFile",
                                      "manifestFile", "scope")}


def _path(root: Path, path: str) -> Path:
    if not isinstance(path, str) or not path or "\x00" in path:
        raise Failure("dependencies", "invalid path dependency")
    result = Path(os.path.abspath(root / path))
    if (root / path).resolve() != result:
        raise Failure("dependencies", "a path dependency crosses a symbolic link")
    return result


def _check_core(runtime: Runtime, root: Path, entry: dict):
    if entry.get("configFile") != "lakefile.toml" or entry.get("copy"):
        raise Failure("dependencies", "unsupported Core configuration")
    if entry.get("type") == "path":
        if _path(root, entry.get("dir")) != CORE:
            raise Failure("dependencies", f"Core path mismatch, use the CLI from {entry.get('dir')}")
    elif entry.get("type") == "git":
        url = entry.get("url", "")
        if (not isinstance(url, str) or url.removesuffix(".git") not in CORE_URLS
                or entry.get("subDir") or not re.fullmatch("[0-9a-f]{40}", runtime.revision)
                or entry.get("rev") != runtime.revision or entry.get("inputRev") != runtime.revision):
            raise Failure("dependencies", f"Core revision mismatch, expected {runtime.revision}")
        paths = ["SigabaNeo", "SigabaNeoDSL", "SigabaNeoStd", "SigabaNeoLatex", "SigabaNeo.lean",
                 "SigabaNeoDSL.lean", "SigabaNeoStd.lean", "SigabaNeoLatex.lean", "lakefile.toml", "lean-toolchain",
                 "lake-manifest.json"]
        if _git(CORE, "status", "--porcelain", "--untracked-files=all", "--", *paths):
            raise Failure("dependencies", "a Git-pinned Core requires clean library sources")
    else:
        raise Failure("dependencies", "expected a pinned SigabaNeo Git or path dependency")


def _local_path(root: Path, name: str, entry: dict, grants: dict[str, Path]) -> Path:
    if entry.get("type") != "path" or entry.get("copy"):
        raise Failure("dependencies", f"unsupported dependency {name}, use a local path package")
    path = _path(root, entry.get("dir"))
    if path == root or (not path.is_relative_to(root) and grants.get(name) != path):
        raise Failure("dependencies", f"{name} is outside the project, supply --dependency {name}=DIR")
    if not path.is_dir():
        raise Failure("dependencies", f"unavailable path dependency {name}")
    if configuration(path) != entry.get("configFile"):
        raise Failure("dependencies", f"Lake configuration mismatch for {name}")
    return path


def _package_sources(root: Path, destination: Path, excluded: set[Path], budget: list[int]) -> dict:
    """Copy only Lean sources and configuration. A build cache is never an input."""
    files = {}
    destination.mkdir()
    for directory, dirs, names in os.walk(root, followlinks=False):
        parent = Path(directory)
        dirs[:] = [d for d in dirs if d not in {".git", ".lake", "__pycache__"}
                   and parent / d not in excluded]
        for d in dirs:
            if (parent / d).is_symlink():
                raise Failure("source", f"symlinked source directory: {parent / d}")
        for name in names:
            if not (name.endswith(".lean") or (parent == root and name in
                    ("lakefile.toml", "lean-toolchain", "lake-manifest.json"))):
                continue
            path = parent / name
            data = source_text(path).encode()
            budget[0] -= len(data)
            budget[1] -= 1
            if min(budget) < 0:
                raise Failure("source", "project exceeds 96 MiB or 5000 source files")
            rel = path.relative_to(root)
            copy = destination / rel
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(data)
            files[str(rel)] = digest(data)
    return files


def _check_packages(plan: dict, root: str, roots: dict, entries: dict):
    seen = set()
    graph: dict[str, list[str]] = {}
    for pkg in plan["packages"]:
        name = pkg["name"]
        if name not in roots or name in seen or pkg["declared"] != name:
            raise Failure("dependencies", f"unexpected or duplicate Lake package {name}")
        seen.add(name)
        dependencies = [dep["name"] for dep in pkg["dependencies"]]
        graph[name] = dependencies
        if len(set(dependencies)) != len(dependencies):
            raise Failure("dependencies", f"duplicate dependency in {name}")
        for dep in pkg["dependencies"]:
            key = dep["name"]
            lock = entries.get(key)
            if not lock:
                raise Failure("dependencies", f"{name} requires missing dependency {key}")
            if lock["type"] == "path":
                location = CORE if key == "SigabaNeo" else roots[key]
                if not dep.get("path") or _path(roots[name], dep["path"]) != location:
                    raise Failure("dependencies", f"configured path for {key} differs from lock")
            elif (dep.get("url") != lock.get("url")
                  or dep.get("revision") != lock.get("inputRev")):
                raise Failure("dependencies", f"configured Git pin for {key} differs from lock")
    if seen != set(roots):
        raise Failure("dependencies", "Lake dependency closure differs from manifest")
    reachable, stack = set(), [root]
    while stack:
        cur = stack.pop()
        if cur in reachable:
            continue
        reachable.add(cur)
        stack.extend(dep for dep in graph.get(cur, ()) if dep in graph or dep == "SigabaNeo")
    if "SigabaNeo" not in reachable:
        raise Failure("dependencies", "the selected project must require SigabaNeo")


def _options(options: dict) -> list[str]:
    if not isinstance(options, dict):
        raise Failure("resolution", "invalid Lean options")
    flags = []
    for key, value in sorted(options.items()):
        lean_name(key)
        if type(value) not in (str, bool, int) or "\x00" in str(value) or len(str(value)) > 4096:
            raise Failure("resolution", f"unsupported Lean option {key}")
        encoded = value if isinstance(value, str) else json.dumps(value, ensure_ascii=False)
        flags.append(f"-D{key}={encoded}")
    return flags


def _closure(runtime: Runtime, sources: Path, target: str, root: str, plan: dict,
             files: dict) -> list[dict]:
    by_name = {}
    for item in plan["modules"]:
        name, package = module_name(item["module"]), item["package"]
        if name in by_name or package not in files or (name == target and package != root):
            raise Failure("resolution", f"ambiguous or incorrect module ownership: {name}")
        rel = Path(item["source"])
        suffix = module_file(name).parts
        if (rel.is_absolute() or ".." in rel.parts or str(rel) not in files[package]
                or rel.parts[-len(suffix):] != suffix):
            raise Failure("resolution", f"source for {name} is outside its package")
        top = name.split(".")[0]
        if top == "AssumptionLedger" or any((lib / top).is_dir() or (lib / (top + ".olean")).exists()
                                            for lib in runtime.search):
            raise Failure("resolution", f"module {name} shadows a pinned library")
        _options(item["options"])
        by_name[name] = dict(module=name, package=package, source=str(rel),
                             text=source_text(sources / package / rel), options=item["options"],
                             imports=[module_name(n) for n in item["imports"]])
    if target not in by_name:
        raise Failure("resolution", f"no project source for {target}")
    # Compile dependencies before importers. The checker verifies the actual loaded set.
    done, visiting, ordered = set(), set(), []
    stack = [(target, False)]
    while stack:
        name, finished = stack.pop()
        if name in done:
            continue
        if name not in by_name:
            artifact = module_file(name).with_suffix(".olean")
            if not any((lib / artifact).is_file() for lib in runtime.search):
                raise Failure("dependencies", f"missing import or unprovisioned dependency: {name}")
            done.add(name)
        elif finished:
            done.add(name)
            visiting.remove(name)
            ordered.append(by_name[name])
        else:
            if name in visiting:
                raise Failure("resolution", f"cyclic import of {name}")
            visiting.add(name)
            stack.append((name, True))
            stack.extend((n, False) for n in reversed(by_name[name]["imports"]))
    if len(ordered) != len(by_name):
        raise Failure("resolution", "unreachable source in Lake result")
    return ordered


class Project:
    """A disposable snapshot. Only explicit path grants may extend the input directory."""

    def __init__(self, runtime: Runtime, scratch: Path, root: Path, target: str,
                 grants: dict[str, Path]):
        lock = read_object(root / "lake-manifest.json", "dependencies")
        packages = lock.get("packages")
        if not isinstance(packages, list) or not all(isinstance(e, dict) for e in packages):
            raise Failure("dependencies", "invalid Lake package list")
        entries = {package_name(e): e for e in packages}
        name = package_name(lock)
        if len(entries) != len(packages) or name in entries:
            raise Failure("dependencies", "duplicate package name in Lake manifest")
        if "SigabaNeo" not in entries:
            raise Failure("dependencies", "missing SigabaNeo dependency")
        _check_core(runtime, root, entries["SigabaNeo"])
        for key, pin in runtime.pins.items():
            if key not in entries or _pin(entries[key]) != _pin(pin):
                raise Failure("dependencies", f"missing or mismatched pinned dependency {key}")
        if grants.keys() - (entries.keys() - runtime.locations.keys()):
            raise Failure("dependencies", "unexpected external dependency grant")
        roots = {name: root}
        for key, entry in entries.items():
            if key not in runtime.locations:
                roots[key] = _local_path(root, key, entry, grants)
        if len(set(roots.values())) != len(roots):
            raise Failure("dependencies", "ambiguous local package directories")
        if any(scratch.is_relative_to(p) for p in roots.values()):
            raise Failure("project", "choose a TMPDIR outside the selected input directories")
        sources = scratch / "sources"
        sources.mkdir()
        budget = [MAX_TOTAL, 5000]
        files = {}
        for key, directory in roots.items():
            exclude = set(roots.values()) | set(runtime.locations.values())
            files[key] = _package_sources(directory, sources / key, exclude, budget)
            (sources / key / ".lake").mkdir()
            pin = sources / key / "lean-toolchain"
            if (key == name or pin.is_file()) and source_text(pin).strip() != runtime.pin:
                raise Failure("environment", f"toolchain mismatch for {key}, expected {runtime.pin}")
        if read_object(sources / name / "lake-manifest.json", "dependencies") != lock:
            raise Failure("dependencies", "manifest changed while staging")
        self.source_digest = fingerprint(files)
        self.locks = fingerprint(dict(core=runtime.core_digest, pins=runtime.pins))
        self.dependency_digest = fingerprint(
            dict(locks=self.locks, local={k: v for k, v in files.items() if k != name}))

        # Let Lake read the original configuration and resolve the locked graph, but override
        # every location with a provisioned read-only tree. No checkout or fetch is needed.
        pinned = scratch / "pinned"
        locations = []
        for key, entry in entries.items():
            location = "/sources/" + key
            if key in runtime.locations:
                config = entry["configFile"]
                (pinned / key / ".lake").mkdir(parents=True)
                (pinned / key / config).write_bytes((runtime.locations[key] / config).read_bytes())
                location = "/pinned/" + key
            locations.append(dict(name=entry["name"], type="path", dir=location,
                                  inherited=entry["inherited"], configFile=entry["configFile"]))
        overrides = scratch / "locations.json"
        overrides.write_text(json.dumps(dict(lock, packages=locations)))
        output = scratch / "resolution"
        output.mkdir()
        lake_dir = scratch / "lake"
        lake_dir.mkdir()
        cwd = "/sources/" + name
        # Lake's configuration elaborator has native initializers in the pinned shared library.
        runtime.run("resolution", ["/lean/bin/lean", "--load-dynlib=/lean/lib/lean/libLake_shared.so",
                                   "--run", "/Resolve.lean", target],
                    readonly={"/sources": sources, "/pinned": pinned, "/locations.json": overrides,
                              "/Resolve.lean": CORE / "python/Resolve.lean"},
                    writable={"/out": output, cwd + "/.lake": lake_dir},
                    cwd=cwd, search="/lean/lib/lean")
        plan = read_object(output / "plan.json", "resolution", MAX_SOURCE)
        _check_packages(plan, name, roots, entries)
        self.modules = _closure(runtime, sources, target, name, plan, files)


def _build_module(runtime: Runtime, scratch: Path, library: Path, item: dict, approved: bool) -> Path:
    """Give each compiler one source, frozen imports and its own empty output directory."""
    name = item["module"]
    rel = module_file(name)
    work = scratch / f"module-{name}"
    work.mkdir()
    source = work / "input.lean"
    source.write_bytes(item["text"].encode())
    out = work / "output"
    out.mkdir()
    phase = "approval" if approved else "build"
    runtime.run(phase, ["/lean/bin/lean", *_options(item["options"]), "-R", "/src",
                        "-o", f"/out/{rel.stem}.olean", f"/src/{rel}"],
                readonly={"/modules": library, f"/src/{rel}": source}, writable={"/out": out},
                search=runtime.lean_path + ":/modules")
    return out


def _freeze_module(library: Path, name: str, out: Path, approved: bool):
    """Only the exact requested module's regular Lean output files cross this boundary."""
    phase = "approval" if approved else "build"
    rel = module_file(name)
    dest = library / rel.with_suffix(".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists():
        raise Failure(phase, f"duplicate output {name}")
    for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
        artifact = out / (rel.stem + suffix)
        if suffix != ".olean" and not os.path.lexists(artifact):
            continue
        try:
            fd = os.open(artifact, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
            try:
                st = os.fstat(fd)
                if not stat.S_ISREG(st.st_mode) or st.st_size > 512 << 20:
                    raise Failure(phase, f"unsafe or oversized output for {name}")
                with os.fdopen(fd, "rb", closefd=False) as src:
                    with (dest.parent / artifact.name).open("xb") as dst:
                        shutil.copyfileobj(src, dst)
            finally:
                os.close(fd)
        except OSError as exc:
            raise Failure(phase, f"missing or unsafe build artifact for {name}: {exc}") from exc


def compile_module(runtime: Runtime, scratch: Path, library: Path, item: dict, approved: bool):
    out = _build_module(runtime, scratch, library, item, approved)
    _freeze_module(library, item["module"], out, approved)


def compile_modules(runtime: Runtime, scratch: Path, library: Path, items: list[dict],
                    *, approved: bool, jobs: int):
    """Freeze each dependency level before exposing it to any other compiler.

    Approved and candidate sources are scheduled in separate calls. Keep the original serial
    order by default and keep the resolved module order in the checker's evidence in all modes.
    """
    if jobs == 1 or len(items) < 2:
        for item in items:
            compile_module(runtime, scratch, library, item, approved)
        return
    by_name = {item["module"]: item for item in items}
    order = TopologicalSorter({name: [i for i in item["imports"] if i in by_name]
                               for name, item in by_name.items()})
    order.prepare()  # The resolved closure has already been checked for cycles.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        try:
            while order.is_active():
                ready = order.get_ready()
                builds = {name: pool.submit(_build_module, runtime, scratch, library,
                                            by_name[name], approved) for name in ready}
                for future in as_completed(builds.values()):
                    future.result()
                # No compiler may observe a partial file or a sibling's in-progress output.
                for name in ready:
                    _freeze_module(library, name, builds[name].result(), approved)
                order.done(*ready)
        except BaseException:
            runtime.cancel()
            pool.shutdown(wait=True, cancel_futures=True)
            raise
