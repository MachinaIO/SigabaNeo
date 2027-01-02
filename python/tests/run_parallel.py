"""Run the Python tests in parallel, or only those a change can affect.

    python3 python/tests/run_parallel.py                 every test, `-j` workers
    python3 python/tests/run_parallel.py test_check test_project    the units whose name contains a pattern
    python3 python/tests/run_parallel.py --changed       the tests of the files changed since
                                                         `origin/main` (committed or not)
    python3 python/tests/run_parallel.py --changed=HEAD  … since another revision
    python3 python/tests/run_parallel.py --list          print the units and exit

Every unit runs in its own `python3 -m unittest` process, so each has its own temporary
directories (`setUpModule`), and its output is shown only if it fails. A unit is a test module,
or, for the modules in `SPLIT`, one of its classes or test methods: those are the slow ones, and
their module setup is cheap. Units start longest first (`WEIGHT`, seconds measured on one run).

Inside a unit, `SIGABA_TEST_JOBS` (`--inner`, default 4) bounds the Lean processes a test may run
at once (`common.jobs`). Units start only while their memory fits a budget (`--memory`, default 70%
of the available memory): each unit needs its measured peak (`MEMORY`), times `--inner` for the
units that run Lean processes concurrently (`INNER`). A single Lean process of the benchmark
tests takes about 9 GB; running more at once than the memory holds gets them killed (and
possibly other processes of the session).

`--changed` maps each changed file to the tests that can see it (`affected`): a test module to
itself; a Python module under `python/` to the test modules importing it (transitively); the
fixtures under `tests/` to the tests reading them; any Lean source or Lake configuration of the
core to every test that runs Lean (they all import the core, and the cases import the std);
distribution files to the packaging tests. A file it does not know selects
everything.
"""

from __future__ import annotations

import argparse
import ast
import os
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
PYTHON = REPO / "python"

# Modules split into smaller units: by test method (cheap module setup) or by class (each class
# has an expensive setUpClass of its own; the module setup runs once per unit).
SPLIT = {"test_check": "method", "test_project": "class", "test_benchmark": "class"}

# Approximate durations used only for starting longer units first.
WEIGHT = {
    "test_project.Binding": 150,
    "test_project.External": 130,
    "test_project.Approved": 95,
    "test_project.Setup": 12,
    "test_gpu_audit": 56,
    "test_distribution": 110,
    "test_migration": 60,
    "test_submission": 90,
    "test_ledger": 110,
    "test_consumer": 10,
    "test_release": 6,
    "test_cli": 3,
    "test_evidence": 1,
    "test_circuit": 5,
    "test_statement": 1,
    "test_benchmark.Certificates": 89,
    "test_check.Cases.test_cases": 83,
    "test_benchmark.Sampling": 71,
    "test_benchmark.Solutions": 64,
    "test_check.Negative.test_hypothesis_axioms": 62,
    "test_benchmark.Linking": 52,
    "test_check.Negative.test_eta_and_negated": 36,
    "test_lwemodel_primal": 36,
    "test_check.Negative.test_fresh_directories": 33,
    "test_check.Negative.test_text_macro": 31,
    "test_check.Negative.test_check_ignores_workspace_configuration": 29,
    "test_check.Negative.test_tampered_definitions": 24,
    "test_kyber": 24,
    "test_check.Negative.test_axiom": 20,
    "test_check.Negative.test_build_cannot_tamper": 19,
    "test_check.Negative.test_definitions_taken_before_the_proof_builds": 18,
    "test_check.Negative.test_kernel_bypass": 17,
    "test_check.Negative.test_native_decide": 16,
    "test_check.Negative.test_sandbox_hides_the_host": 16,
    "test_check.Negative.test_sorry": 16,
    "test_check.Negative.test_target_from_solution": 16,
    "test_check.Negative.test_weakened": 16,
    "test_check.Negative.test_missing": 13,
    "test_benchmark.NegativeFacts": 12,
    "test_check.Dev.test_dev": 10,
    "test_hardness": 9,
    "test_check.Negative.test_symlinked_output_path": 8,
    "test_lwemodel_dual": 4,
    "test_lwemodel_misc": 2,
}

# Peak memory in GB of a unit's largest process (measured once, with some margin); a unit missing
# here is assumed to need 4 GB. The units of `INNER` run up to `--inner` such processes at once.
MEMORY = {"test_benchmark.Certificates": 10, "test_benchmark.Sampling": 10,
          "test_benchmark.Solutions": 10, "test_benchmark.Linking": 10,
          "test_benchmark.NegativeFacts": 4, "test_check.Negative.test_tampered_definitions": 10,
          "test_kyber": 4, "test_check.Dev.test_dev": 4,
          "test_hardness": 2, "test_lwemodel_primal": 2, "test_lwemodel_dual": 2,
          "test_lwemodel_misc": 2, "test_submission": 12,
          "test_project.Binding": 8, "test_project.Approved": 8,
          "test_project.External": 8, "test_project.Setup": 4, "test_distribution": 8,
          "test_migration": 8, "test_ledger": 6, "test_gpu_audit": 22}
INNER = {"test_benchmark.Certificates", "test_benchmark.Sampling", "test_benchmark.Solutions",
         "test_benchmark.Linking", "test_check.Cases.test_cases"}

# Include the public entry point and subprocess consumers that an import scan cannot see.
PROJECT = {"test_consumer", "test_project", "test_submission", "test_distribution", "test_migration"}
INTERFACE = PROJECT | {"test_cli", "test_evidence", "test_statement", "test_release"}
FIXTURES = {"tests/cases/": {"test_check"}, "tests/generators/": {"test_benchmark"},
            "experiments/nanoclimb/": {"test_nanoclimb", "test_exact_score"},
            "plugin/": {"test_distribution"}, ".claude-plugin/": {"test_distribution"},
            ".agents/": {"test_distribution"}, ".claude/": {"test_distribution"},
            "tests/integration/": PROJECT, "tests/prepare_example.py": PROJECT,
            "tests/container_smoke.py": INTERFACE, "bin/": INTERFACE,
            "AssumptionLedger/": {"test_ledger"}, ".github/scripts/audit_ledger.py": {"test_ledger"},
            ".github/workflows/": INTERFACE, "docker/": INTERFACE, ".dockerignore": INTERFACE}
IGNORED = ("docs/", "AdvancedCryptography/", "README", "AGENTS.md", "CLAUDE.md", "LICENSE")


def default_jobs() -> int:
    """Units at once, before the memory budget: half the CPUs, at most 12."""
    return max(1, min((os.cpu_count() or 2) // 2, 12))


def modules() -> list[str]:
    return sorted(p.stem for p in HERE.glob("test_*.py"))


def units(module: str) -> list[str]:
    """The test ids run as one process each: the module, or its classes or methods."""
    how = SPLIT.get(module)
    if how is None:
        return [module]
    sys.path[:0] = [str(HERE), str(PYTHON)]
    suite = unittest.defaultTestLoader.loadTestsFromName(module)
    ids = []

    def walk(s):
        for t in s:
            if isinstance(t, unittest.TestSuite):
                walk(t)
            else:
                tid = t.id()
                ids.append(tid if how == "method" else tid.rsplit(".", 1)[0])
    walk(suite)
    return list(dict.fromkeys(ids))


def imports(path: Path) -> set[str]:
    """The top-level modules a Python file (or every file of a package directory) imports."""
    if path.is_dir():
        return set().union(*(imports(p) for p in path.rglob("*.py")))
    try:
        tree = ast.parse(path.read_text())
    except (OSError, SyntaxError):
        return set()
    out = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            out |= {a.name.split(".")[0] for a in n.names}
        elif isinstance(n, ast.ImportFrom) and n.module and n.level == 0:
            out.add(n.module.split(".")[0])
    return out


def lean_tests() -> set[str]:
    """The test modules that run Lean directly or through the verifier."""
    lean_mods = {"sigaba_neo", "sigaba_verify"}
    out = PROJECT | {"test_release"}
    for m in modules():
        text = (HERE / f"{m}.py").read_text()
        if imports(HERE / f"{m}.py") & lean_mods or '"lake"' in text or "'lake'" in text:
            out.add(m)
    return out


def importers() -> dict[str, set[str]]:
    """For each Python module under `python/` (and `common`), the test modules that import it,
    directly or through other modules there."""
    local = {p.stem: p for p in PYTHON.glob("*.py")} | {"common": HERE / "common.py"} | \
        {p.name: p for p in PYTHON.iterdir() if p.is_dir() and (p / "__init__.py").exists()}
    deps = {m: imports(p) & set(local) for m, p in local.items()}
    out: dict[str, set[str]] = {m: set() for m in local}
    for t in modules():
        seen, todo = set(), list(imports(HERE / f"{t}.py") & set(local))
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo += deps[m] - seen
        for m in seen:
            out[m].add(t)
    return out


def affected(files: list[str]) -> set[str] | None:
    """The test modules the changed files can affect; None for all of them."""
    out: set[str] = set()
    users = importers()
    for f in files:
        p = Path(f)
        if f.startswith("AdvancedCryptography/PE/") and p.suffix == ".lean":
            out.add("test_circuit")
            continue
        if f.startswith(IGNORED):
            continue
        if f.startswith("python/tests/") and p.stem.startswith("test_"):
            out.add(p.stem)
        elif f in ("tests/run.sh", "python/tests/run_parallel.py"):
            return None
        elif f.startswith("python/sigaba_") or f == "python/Resolve.lean":
            out |= INTERFACE | users.get(p.stem, set())
        elif f.startswith("python/") and p.suffix == ".py" and \
                (top := p.parts[1] if len(p.parts) > 2 else p.stem) in users:
            out |= users[top]
        elif any(f.startswith(k) for k in FIXTURES):
            out |= {t for k, ts in FIXTURES.items() if f.startswith(k) for t in ts}
        elif p.suffix == ".lean" or p.name in ("lakefile.toml", "lean-toolchain",
                                                "lake-manifest.json"):
            out |= lean_tests()
        elif p.suffix == ".md":
            continue
        else:
            return None
    return out


def changed_files(base: str) -> list[str]:
    def git(*a: str) -> list[str]:
        r = subprocess.run(["git", "-C", str(REPO), *a], text=True, capture_output=True)
        if r.returncode != 0:
            raise SystemExit(f"git {' '.join(a)}: {r.stderr.strip()}")
        return [l for l in r.stdout.splitlines() if l]
    merge_base = git("merge-base", base, "HEAD")[0]
    return sorted(set(git("diff", "--name-only", merge_base)) |
                  set(git("ls-files", "--others", "--exclude-standard")))


def run_unit(unit: str, inner: int) -> tuple[str, int, float, float, str]:
    """Run one unit; its exit code, seconds, peak memory in GB (the largest process of the unit,
    Lean included) and output."""
    env = {**os.environ, "SIGABA_TEST_JOBS": str(inner)}
    t = time.time()
    with tempfile.TemporaryFile("w+") as out:
        p = subprocess.Popen([sys.executable, "-m", "unittest", "-v", unit], cwd=HERE, env=env,
                             text=True, stdout=out, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0)
        text = out.read()
    return unit, p.returncode, time.time() - t, usage.ru_maxrss / 2 ** 20, text


class Budget:
    """At most `jobs` units at once, and the units' memory (`need`, in GB) within `gb`; a unit
    that needs more than all of it runs alone."""

    def __init__(self, jobs: int, gb: float):
        self.jobs, self.gb, self.used, self.running = jobs, gb, 0.0, 0
        self.cond = threading.Condition()

    def acquire(self, need: float) -> None:
        with self.cond:
            self.cond.wait_for(lambda: self.running == 0 or
                               (self.running < self.jobs and self.used + need <= self.gb))
            self.used += need
            self.running += 1

    def release(self, need: float) -> None:
        with self.cond:
            self.used -= need
            self.running -= 1
            self.cond.notify_all()


def available_gb() -> float:
    try:
        with open("/proc/meminfo") as f:
            return next(int(l.split()[1]) for l in f if l.startswith("MemAvailable:")) / 2 ** 20
    except (OSError, StopIteration, ValueError):
        return 16.0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("patterns", nargs="*", help="run the units whose id contains one of these")
    ap.add_argument("-j", "--jobs", type=int, help="units at once (default: by memory and CPUs)")
    ap.add_argument("--inner", type=int, default=4, help="Lean processes per unit (SIGABA_TEST_JOBS)")
    ap.add_argument("--changed", nargs="?", const="origin/main", metavar="BASE",
                    help="only the tests the changes since BASE (default origin/main) can affect")
    ap.add_argument("--memory", type=float, metavar="GB",
                    help="memory the units may use together (default: 70%% of the available)")
    ap.add_argument("--list", action="store_true", help="print the units and exit")
    a = ap.parse_args(argv)
    a.jobs = a.jobs or default_jobs()

    mods = modules()
    if a.changed:
        files = changed_files(a.changed)
        hit = affected(files)
        if hit is not None:
            mods = [m for m in mods if m in hit]
        print(f"{len(files)} changed files since {a.changed}: "
              f"{'all tests' if hit is None else ', '.join(mods) or 'no test'}", flush=True)
    todo = [u for m in mods for u in units(m)]
    if a.patterns:
        todo = [u for u in todo if any(p in u for p in a.patterns)]
    todo.sort(key=lambda u: -WEIGHT.get(u, 10 ** 6))
    if a.list or not todo:
        print("\n".join(todo))
        return 0

    gb = a.memory or 0.7 * available_gb()
    budget = Budget(a.jobs, gb)
    print(f"{len(todo)} units, at most {a.jobs} at a time within {gb:.0f} GB, "
          f"{a.inner} Lean processes each", flush=True)
    start, failed = time.time(), []

    def guarded(u: str):
        need = MEMORY.get(u, 4.0) * (a.inner if u in INNER else 1)
        budget.acquire(need)
        try:
            return run_unit(u, a.inner)
        finally:
            budget.release(need)

    with ThreadPoolExecutor(max_workers=len(todo)) as pool:
        futs = [pool.submit(guarded, u) for u in todo]
        for f in as_completed(futs):
            unit, rc, dt, peak, out = f.result()
            tail = out.strip().splitlines()[-1] if out.strip() else ""
            print(f"{'ok  ' if rc == 0 else 'FAIL'} {dt:7.1f}s {peak:5.1f} GB  {unit}  ({tail})",
                  flush=True)
            if rc != 0:
                failed.append((unit, out))
    for unit, out in failed:
        print(f"\n{'=' * 70}\nFAIL: {unit}\n{'=' * 70}\n{out}")
    print(f"\n{len(todo) - len(failed)}/{len(todo)} units passed in {time.time() - start:.0f}s")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
