"""Build the seed once and measure candidate circuits in Sigaba's Lean sandbox."""

from __future__ import annotations

import argparse
import errno
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "python")]

import score_circuit  # noqa: E402
import sigaba_circuit  # noqa: E402
from sigaba_project import (Project, compile_modules, lean_name, module_file, module_name,
                            source_text)  # noqa: E402
from sigaba_runtime import Failure, Runtime, digest, fingerprint, read_object, read_regular  # noqa: E402


def measure(runtime, scratch, library, task, cache):
    """Generate the report from the candidate theorem, never from worker-provided JSON."""
    probe = scratch / "Report.lean"
    probe.write_text(score_circuit.probe(task["module"], task["submission"], task["objective"]))
    output = scratch / "report"
    output.mkdir()
    # Lean must remain PID 1 for the verifier sandbox's /proc/1/exe mapping.
    try:
        runtime.run("report", ["/bin/sh", "-c", "exec /lean/bin/lean /Report.lean > /out/result"],
                    readonly={"/Report.lean": probe, "/modules": library}, writable={"/out": output},
                    search=runtime.lean_path + ":/modules")
    except Failure as exc:
        detail = read_regular(output / "result")
        if detail:
            raise ValueError(detail[-3000:]) from exc
        raise
    text = read_regular(output / "result", 256 << 20)
    if not text:
        raise ValueError("missing or oversized circuit report")
    report = json.loads(text.rstrip().rsplit("\n", 1)[-1])
    decl = report["submission"]
    if (decl["module"], decl["theorem"]) != (task["module"], task["submission"]):
        raise ValueError("wrong submission module or theorem")
    if "problemModule" in task and decl["problemModule"] != task["problemModule"]:
        raise ValueError("changed problem module")
    if "baseline" in task and decl.get("parameters") != task["baseline"].get("parameters"):
        raise ValueError("changed public NAND parameter environment")
    result = score_circuit.score(report, cache=cache, **task["objective"])
    return result, decl["problemModule"]


def select_keep(modules, target, problem_module, requested, parameters=None):
    """Protect the problem, public size functions and all their imports."""
    protected = {problem_module}
    if parameters:
        protected.add(parameters["module"])
    for item in reversed(modules):
        if item["module"] in protected:
            protected.update(item["imports"])
    paths = {item["source"]: item["module"] for item in modules}
    if requested:
        if len(set(requested)) != len(requested):
            raise ValueError("duplicate --keep file")
        for path in requested:
            if path not in paths or paths[path] in protected:
                raise ValueError(f"not an editable submission source: {path!r}")
        return requested
    keep = [path for path, name in paths.items()
            if (name == target or name.startswith(target + ".")) and name not in protected]
    if not keep:
        raise ValueError("no editable submission modules")
    return keep


def prepare(run: Path, cache: Path, args, objective: dict) -> dict:
    """Resolve the local import closure and cache its compiler outputs outside the worker tree."""
    target = module_name(args.module or args.submission)
    submission = lean_name(args.submission)
    runtime = Runtime(args.eval_timeout)
    task = dict(module=target, submission=submission, objective=objective,
                jobs=args.jobs, timeout=args.eval_timeout, identity=runtime.identity)
    library = cache / "library"
    with tempfile.TemporaryDirectory(prefix="climb-init-") as tmp:
        scratch = Path(tmp)
        project = Project(runtime, scratch, args.project.resolve(), target, {})
        modules = project.modules
        if len({item["package"] for item in modules}) != 1:
            raise ValueError("expected one local package for the search workspace")
        if any(".nanoclimb" in Path(item["source"]).parts for item in modules):
            raise ValueError("source paths cannot include NanoClimb state")
        library.mkdir(parents=True)
        compile_modules(runtime, scratch, library, modules, approved=False, jobs=args.jobs)
        result, owner = measure(runtime, scratch, library, task, cache)
    task["problemModule"] = owner
    task["keep"] = select_keep(modules, target, owner, args.keep, result.get("parameters"))
    (run / "lean-toolchain").write_text(runtime.pin + "\n")
    for item in modules:
        path = run / item["source"]
        path.parent.mkdir(parents=True, exist_ok=True)
        data = item.pop("text").encode()
        path.write_bytes(data)
        item["hash"] = digest(data)
    task["modules"] = modules
    task["baseline"] = result
    (cache / "task.json").write_text(json.dumps(task, indent=2) + "\n")
    return task


def changes(task, candidate: Path):
    """Invalidate changed files and all importers in the seed's topological order."""
    dirty = set()
    keep = set(task["keep"])
    rebuild = []
    for item in task["modules"]:
        data = source_text(candidate / item["source"])
        if digest(data.encode()) != item["hash"]:
            if item["source"] not in keep:
                raise ValueError(f"changed frozen source: {item['source']}")
        elif dirty.isdisjoint(item["imports"]):
            continue
        dirty.add(item["module"])
        rebuild.append(dict(item, text=data))
    return rebuild


def task_id(task: dict) -> str:
    """Bind the plan to one task, cached baseline and evaluator version."""
    return fingerprint([task, digest(Path(__file__).read_bytes()),
                        digest(Path(score_circuit.__file__).read_bytes()),
                        digest(Path(sigaba_circuit.__file__).read_bytes())])


def evaluate(cache: Path, expected: str, candidate: Path) -> dict:
    task = read_object(cache / "task.json", "task", 32 << 20)
    if task_id(task) != expected:
        raise ValueError("task or evaluator changed since init, start a new run")
    if set(task["objective"]) != {"problem", "order"} or "kappa" in task["baseline"]:
        raise ValueError("unexpected scoring objective, start a new run")
    runtime = Runtime(task["timeout"])
    if runtime.identity != task["identity"]:
        raise ValueError("Sigaba installation changed since init, start a new run")
    rebuild = changes(task, candidate)
    if not rebuild:
        baseline = task["baseline"]
        if score_circuit.rank(cache, baseline["values"], baseline.get("parameters")) != baseline["score"]:
            raise ValueError("score registry differs from the baseline")
        return baseline
    # Cached artifact names have a module stem and one or more suffixes (e.g. .olean.private).
    base = cache / "library"
    dirty = {module_file(item["module"]).with_suffix("") for item in rebuild}

    def reuse(src, dst):
        rel = Path(src).relative_to(base)
        if rel.parent / rel.name.partition(".")[0] in dirty:
            return
        try:
            os.link(src, dst)
        except OSError as exc:
            if exc.errno != errno.EXDEV:
                raise
            shutil.copyfile(src, dst)

    # NanoClimb owns TMPDIR and removes it even after an evaluator timeout.
    with tempfile.TemporaryDirectory(prefix="climb-build-") as tmp:
        scratch = Path(tmp)
        library = scratch / "modules"
        shutil.copytree(base, library, copy_function=reuse)
        compile_modules(runtime, scratch, library, rebuild, approved=False, jobs=task["jobs"])
        result, _ = measure(runtime, scratch, library, task, cache)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("task_id")
    args = parser.parse_args()
    sys.setrecursionlimit(12000)
    try:
        result = evaluate(args.cache, args.task_id, Path.cwd())
    except (Failure, OSError, ValueError, KeyError, TypeError, AttributeError, RecursionError) as exc:
        parser.error(str(exc))
    print(json.dumps(result))
    # NanoClimb scans backwards for score tags, including ones inside JSON strings.
    print(f"NANOCLIMB_SCORE={result['score']}")


if __name__ == "__main__":
    main()
