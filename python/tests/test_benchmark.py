"""The trusted checks of certified task generators (`SigabaNeo.Trusted.GeneratorCheck`) on the
bootstrap fixtures of `tests/generators/`.

    python3 -m unittest discover -s python/tests -p 'test_benchmark.py' -v

A temporary Lake workspace requires this core and the fixture family package
(`tests/generators/families/`, `BenchFamilies.*`, copied beside the workspace: the gate takes the
family from outside the workspace, as a reviewed family), and holds the fixture generators
(`Generators.*`) and, once a task is sampled, a solver's modules (`Solvers.*`). The commands run
outside the workspace's configuration, with the core's Lean and search path
(`sigaba_neo.trusted_lean`) and the build outputs of the family package and of the workspace, in the
workspace (whose modules are therefore local and replayed).
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from common import REPO, jobs
from sigaba_neo import CORE, trusted_lean

GENERATORS = REPO / "tests" / "generators"
FAMILIES = GENERATORS / "families"
ATTACK = "BenchFamilies.avoidAttackFamily"
OTHER = "BenchFamilies.avoidBoundFamily"

state: dict = {}


def lean_env(ws: Path) -> dict:
    _, path = trusted_lean()
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    libs = [ws.parent / "families", ws]
    return {**env, "LEAN_PATH": os.pathsep.join(
        [path, *(str(d / ".lake" / "build" / "lib" / "lean") for d in libs)])}


def path_package(name: str, d: Path) -> dict:
    return {"type": "path", "scope": "", "name": name, "manifestFile": "lake-manifest.json",
            "inherited": False, "dir": str(d), "configFile": "lakefile.toml"}


def make_package(d: Path, name: str, lakefile: str, deps: list[dict]) -> None:
    """A Lake package whose manifest lists `deps` and the core's packages, all present already."""
    (d / "lakefile.toml").write_text(lakefile)
    manifest = json.loads((CORE / "lake-manifest.json").read_text())
    manifest.update(name=name, packages=[
        *deps, *[dict(p, inherited=True) for p in manifest["packages"]]])
    (d / "lake-manifest.json").write_text(json.dumps(manifest, indent=1))
    (d / "lean-toolchain").write_text((CORE / "lean-toolchain").read_text())
    (d / ".lake" / "packages").mkdir(parents=True)
    for p in (CORE / ".lake" / "packages").iterdir():
        (d / ".lake" / "packages" / p.name).symlink_to(p)


def make_workspace(d: Path) -> Path:
    """A Lake workspace that requires the core and the fixture family package (a sibling
    directory, so that its modules are not local) and holds the fixture generators."""
    core = f'[[require]]\nname = "SigabaNeo"\npath = {json.dumps(str(CORE))}\n\n'
    fam = d.parent / "families"
    fam.mkdir(parents=True)
    shutil.copy(FAMILIES / "BenchFamilies.lean", fam / "BenchFamilies.lean")
    shutil.copytree(FAMILIES / "BenchFamilies", fam / "BenchFamilies")
    make_package(fam, "BenchFamilies",
                 'name = "BenchFamilies"\n\n' + core + '[[lean_lib]]\nname = "BenchFamilies"\n',
                 [path_package("SigabaNeo", CORE)])
    d.mkdir(parents=True)
    make_package(d, "bench",
                 'name = "bench"\n\n' + core +
                 f'[[require]]\nname = "BenchFamilies"\npath = {json.dumps(str(fam))}\n\n'
                 '[[lean_lib]]\nname = "Generators"\n\n[[lean_lib]]\nname = "Solvers"\n',
                 [path_package("SigabaNeo", CORE), path_package("BenchFamilies", fam)])
    shutil.copy(GENERATORS / "Generators.lean", d / "Generators.lean")
    shutil.copytree(GENERATORS / "Generators", d / "Generators")
    return d


def build(ws: Path, *targets: str) -> None:
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    b = subprocess.run(["lake", "build", *targets], cwd=ws, env=env, text=True,
                       capture_output=True)
    if b.returncode != 0:
        raise AssertionError("build failed:\n" + (b.stdout + b.stderr)[-4000:])


# Commands per Lean process. Each command imports its own environment and keeps it: four took
# 33 GB in one process, one takes 9 GB, so one per process, several processes at once.
BATCH = 1


def run_commands(commands: list[str], result_file: str | None = None) -> list[dict]:
    """Run trusted commands, a few per Lean process; one parsed report per command (and, with
    `result_file`, the last command's JSON file as `file`).

    The batches run concurrently (`jobs()` Lean processes at a time), except the last one when
    `result_file` is asked for: the commands write that file, so the last batch runs alone, after
    the others, and its file is the last command's."""
    batches = [commands[i:i + BATCH] for i in range(0, len(commands), BATCH)]
    head, last = (batches[:-1], batches[-1:]) if result_file else (batches, [])
    with ThreadPoolExecutor(max_workers=jobs()) as pool:
        out = [r for rs in pool.map(lambda b: _run_batch(b, None), head) for r in rs]
    for b in last:
        out += _run_batch(b, result_file)
    return out


def _run_batch(commands: list[str], result_file: str | None) -> list[dict]:
    ws = state["ws"]
    lean, _ = trusted_lean()
    if result_file:
        (ws / result_file).unlink(missing_ok=True)
    r = subprocess.run([lean, "--stdin"], cwd=ws, env=lean_env(ws), text=True,
                       capture_output=True, timeout=1800,
                       input="import SigabaNeo.Trusted.GeneratorCheck\n" + "\n".join(commands) + "\n")
    out = r.stdout
    if r.returncode != 0 and "sigaba-neo:" not in out:
        raise AssertionError(f"the check did not run (exit {r.returncode}):\n"
                             f"{(out + r.stderr)[-4000:]}")
    chunks = [c for c in re.split(r"(?m)^sigaba-neo: ", out) if c.strip()]
    if len(chunks) != len(commands):
        raise AssertionError(f"expected {len(commands)} reports:\n{out[-4000:]}")
    reports = []
    for c in chunks:
        verdict, _, rest = c.partition("\n")
        rep = {"verdict": verdict.strip(), "report": rest}
        if verdict.strip() != "rejected":
            rep.update(json.loads(rest))
        reports.append(rep)
    if result_file:
        reports[-1]["file"] = json.loads((ws / result_file).read_text())
    return reports


def gen_check(module: str, family: str, gen: str, cert: str, L: int, k: int, h: int) -> str:
    return (f"#sigaba_generator_check {json.dumps(module)} {json.dumps(family)} {json.dumps(gen)} "
            f"{json.dumps(cert)} {L} {k} {h}")


def sample(module: str, family: str, gen: str, L: int, k: int, level: int, seed: str,
           heartbeats: int | None = None) -> str:
    hb = f" {heartbeats}" if heartbeats is not None else ""
    return (f"#sigaba_generator_sample {json.dumps(module)} {json.dumps(family)} {json.dumps(gen)} "
            f"{L} {k} {level} {json.dumps(seed)}{hb}")


def link(module: str, family: str, gen: str, L: int, k: int, level: int, seed: str,
         bits: str) -> str:
    return (f"#sigaba_generator_link {json.dumps(module)} {json.dumps(family)} {json.dumps(gen)} "
            f"{L} {k} {level} {json.dumps(seed)} {json.dumps(bits)}")


def task_check(module: str, family: str, bits: str, thm: str, forbidden: list[str]) -> str:
    return (f"#sigaba_task_check {json.dumps(module)} {json.dumps(family)} {json.dumps(bits)} "
            f"{json.dumps(thm)}" + "".join(f" {json.dumps(p)}" for p in forbidden))


def setUpModule():
    state["tmp"] = Path(tempfile.mkdtemp(prefix="sigaba-neo-bench-"))
    state["ws"] = make_workspace(state["tmp"] / "ws")
    build(state["ws"], "Generators")


def tearDownModule():
    shutil.rmtree(state["tmp"], ignore_errors=True)


class Certificates(unittest.TestCase):
    """`#sigaba_generator_check`: the exact statement `Certified F L k h gen`, built from the
    policy's family and numbers."""

    @classmethod
    def setUpClass(cls):
        levels, A = "Generators.TwoLevels", "Generators.AvoidAttack"
        level_gen, agen = f"{levels}.generate", f"{A}.generate"
        cls.cases = {
            # Valid attack generators: two levels, one level, and a bounded fiber at h = 4.
            "two-level": gen_check(levels, ATTACK, level_gen, f"{levels}.certified", 2, 8, 8),
            "attack": gen_check(A, ATTACK, agen, f"{A}.certified", 1, 8, 8),
            "prefix": gen_check("Generators.Prefix", ATTACK, "Generators.Prefix.generate",
                                "Generators.Prefix.certified", 1, 8, 4),
            # Rejected.
            "prefix-h8": gen_check("Generators.Prefix", ATTACK, "Generators.Prefix.generate",
                                   "Generators.Prefix.certified", 1, 8, 8),
            "constant-h8": gen_check("Generators.Constant", ATTACK, "Generators.Constant.generate",
                                     "Generators.Constant.certified0", 1, 8, 8),
            "two-level-h4": gen_check(levels, ATTACK, level_gen, f"{levels}.certified", 2, 8, 4),
            "two-level-one-level": gen_check(levels, ATTACK, level_gen, f"{levels}.certified", 1, 8, 8),
            "attack-missing-level": gen_check(A, ATTACK, agen, f"{A}.certified", 2, 8, 8),
            "wrong-family": gen_check("Generators.OwnFamily", ATTACK, level_gen,
                                      "Generators.OwnFamily.certified", 2, 8, 8),
            "own-family": gen_check("Generators.OwnFamily", "Generators.OwnFamily.permissive", level_gen,
                                    "Generators.OwnFamily.certified", 2, 8, 8),
            "sorry": gen_check("Generators.Sorry", ATTACK, level_gen, "Generators.Sorry.certified",
                               2, 8, 8),
            "axiom": gen_check("Generators.Axiom", ATTACK, level_gen, "Generators.Axiom.certified",
                               2, 8, 8),
            "sampled-only": gen_check("Generators.SampledOnly", ATTACK, level_gen,
                                      "Generators.SampledOnly.certified", 2, 8, 8),
            "not-a-family": gen_check(levels, f"{levels}.word", level_gen, f"{levels}.certified", 2, 8, 8),
        }
        names = list(cls.cases)
        cls.results = dict(zip(names, run_commands([cls.cases[n] for n in names],
                                                   "generator-result.json")))

    def verdict(self, name: str) -> dict:
        return self.results[name]

    def test_valid(self):
        for name, (L, k, h) in {"two-level": (2, 8, 8), "attack": (1, 8, 8),
                                "prefix": (1, 8, 4)}.items():
            with self.subTest(name):
                r = self.verdict(name)
                self.assertEqual(r["verdict"], "certified", r)
                self.assertEqual((r["levels"], r["seedBits"], r["diversityBits"]), (L, k, h))
                self.assertLessEqual(set(r["axioms"]), {"propext", "Classical.choice",
                                                        "Quot.sound"})

    def test_result_file(self):
        """The last command's result is written to `generator-result.json`."""
        r = self.results["not-a-family"]
        self.assertEqual(r["file"]["verdict"], "rejected")

    def rejected(self, name: str, why: str):
        r = self.verdict(name)
        self.assertEqual(r["verdict"], "rejected", r)
        self.assertIn(why, r["report"])

    def test_constant_generator(self):
        """A constant generator is certified at h = 0 only (L11); the policy's h = 8 rejects it."""
        self.rejected("constant-h8", "is not SigabaNeo.Benchmark.Certified")

    def test_wrong_diversity(self):
        """The certificate's h is the policy's: neither more (prefix at 8) nor less (two-level at 4)."""
        self.rejected("prefix-h8", "is not SigabaNeo.Benchmark.Certified")
        self.rejected("two-level-h4", "is not SigabaNeo.Benchmark.Certified")

    def test_levels(self):
        """Every advertised level is covered: a generator of one level does not pass a policy of two
        levels, nor two levels one (L09, L12)."""
        self.rejected("attack-missing-level", "is not SigabaNeo.Benchmark.Certified")
        self.rejected("two-level-one-level", "is not SigabaNeo.Benchmark.Certified")

    def test_family(self):
        """The family is the policy's: a true certificate for another family, or for a family the
        generator defines itself (its own `Solvable` and `SameProblem`), is rejected."""
        self.rejected("wrong-family", "is not SigabaNeo.Benchmark.Certified")
        self.rejected("own-family", "is declared in the workspace")
        self.rejected("not-a-family", "is not a family")

    def test_sorry_and_axioms(self):
        self.rejected("sorry", "sorryAx")
        self.rejected("axiom", "Generators.Axiom.cheat")

    def test_sampled_only(self):
        """Solvability at one sampled seed is not the universal certificate (L09)."""
        self.rejected("sampled-only", "is not SigabaNeo.Benchmark.Certified")


class Sampling(unittest.TestCase):
    """`#sigaba_generator_sample`: the evaluated descriptor, linked by the kernel (L13)."""

    @classmethod
    def setUpClass(cls):
        levels, A = "Generators.TwoLevels", "Generators.AvoidAttack"
        level_gen, agen = f"{levels}.generate", f"{A}.generate"
        slow = ("Generators.Slow", ATTACK, "Generators.Slow.generate", 1, 8, 0, "10110011")
        cls.cases = {
            "two-level-1": sample(levels, ATTACK, level_gen, 2, 8, 1, "10110010"),
            "two-level-1-again": sample(levels, ATTACK, level_gen, 2, 8, 1, "10110010"),
            "two-level-0": sample(levels, ATTACK, level_gen, 2, 8, 0, "10110010"),
            "two-level-other-seed": sample(levels, ATTACK, level_gen, 2, 8, 1, "00000001"),
            "attack": sample(A, ATTACK, agen, 1, 8, 0, "11111111"),
            "level-out-of-range": sample(levels, ATTACK, level_gen, 2, 8, 2, "10110010"),
            "seed-width": sample(levels, ATTACK, level_gen, 2, 8, 1, "1011001"),
            "seed-digits": sample(levels, ATTACK, level_gen, 2, 8, 1, "1011001x"),
            "mismatch": sample("Generators.Mismatch", ATTACK, "Generators.Mismatch.generate",
                               1, 8, 0, "10110011"),
            "timeout": sample(*slow, heartbeats=1000),
            "slow-in-budget": sample(*slow),
        }
        names = list(cls.cases)
        cls.results = dict(zip(names, run_commands([cls.cases[n] for n in names],
                                                   "sample-result.json")))

    def test_linked(self):
        r = self.results["two-level-1"]
        self.assertEqual(r["verdict"], "linked", r)
        # Level 1: one zero, a one, then the seed bits.
        self.assertEqual(r["descriptor"], "0" + "1" + "10110010")
        self.assertEqual(self.results["two-level-0"]["descriptor"], "1" + "10110010")
        self.assertEqual(self.results["two-level-other-seed"]["descriptor"], "0100000001")
        self.assertEqual(self.results["attack"]["descriptor"], "111111111")
        self.assertEqual(self.results["slow-in-budget"]["descriptor"], "110110011")

    def test_deterministic(self):
        a, b = self.results["two-level-1"], self.results["two-level-1-again"]
        self.assertEqual(a["descriptor"], b["descriptor"])

    def test_result_file(self):
        self.assertEqual(self.results["slow-in-budget"]["file"]["verdict"], "linked")

    def rejected(self, name: str, why: str):
        r = self.results[name]
        self.assertEqual(r["verdict"], "rejected", r)
        self.assertIn(why, r["report"])

    def test_rejected(self):
        self.rejected("level-out-of-range", "is not supported")
        self.rejected("seed-width", "has 7 bits, not 8")
        self.rejected("seed-digits", "not a string of 0 and 1")
        # The compiled code (`implemented_by`) disagrees with the definition.
        self.rejected("mismatch", "the kernel does not confirm")
        self.rejected("timeout", "deterministic timeout")


class Linking(unittest.TestCase):
    """`#sigaba_generator_link`: the kernel's check of a given descriptor, with no generator code
    run (the runner links the sampler's output in a separate process)."""

    @classmethod
    def setUpClass(cls):
        levels, M = "Generators.TwoLevels", "Generators.Mismatch"
        cls.cases = {
            "good": link(levels, ATTACK, f"{levels}.generate", 2, 8, 1, "10110010", "0110110010"),
            "wrong-bits": link(levels, ATTACK, f"{levels}.generate", 2, 8, 1, "10110010", "1110110010"),
            "bad-digits": link(levels, ATTACK, f"{levels}.generate", 2, 8, 1, "10110010", "01x"),
            "level": link(levels, ATTACK, f"{levels}.generate", 2, 8, 2, "10110010", "0110110010"),
            # The compiled code would print 0 then the seed; the definition gives 1 then the seed.
            "mismatch-compiled": link(M, ATTACK, f"{M}.generate", 1, 8, 0, "10110011",
                                      "010110011"),
            "mismatch-definition": link(M, ATTACK, f"{M}.generate", 1, 8, 0, "10110011",
                                        "110110011"),
        }
        names = list(cls.cases)
        cls.results = dict(zip(names, run_commands([cls.cases[n] for n in names],
                                                   "link-result.json")))

    def test_link(self):
        r = self.results["good"]
        self.assertEqual(r["verdict"], "linked", r)
        self.assertEqual(r["descriptor"], "0110110010")
        self.assertFalse(r["evaluated"])
        self.assertEqual(self.results["mismatch-definition"]["verdict"], "linked")
        self.assertEqual(self.results["mismatch-definition"]["file"]["verdict"], "linked")

    def test_rejected(self):
        for name, why in (("wrong-bits", "the kernel does not confirm"),
                          ("bad-digits", "not a string of 0 and 1"),
                          ("level", "is not supported"),
                          ("mismatch-compiled", "the kernel does not confirm")):
            r = self.results[name]
            self.assertEqual(r["verdict"], "rejected", (name, r))
            self.assertIn(why, r["report"])


class NegativeFacts(unittest.TestCase):
    """L07, L10: what the acceptance predicates refuse, as kernel-checked theorems
    (`tests/generators/Generators/Negatives.lean`) that use only the standard axioms."""

    THEOREMS = [
        # L07: zero gain; excessive cost; c = k is unsolvable and its target is false.
        "zero_gain_refused", "expensive_refused", "not_strict_unsolvable",
        "not_strict_target_false",
        # L10: varying only the bound earns no entropy.
        "bound_only_not_certified",
    ]

    def test_axioms(self):
        ws = state["ws"]
        lean, _ = trusted_lean()
        names = [f"Generators.Negatives.{t}" for t in self.THEOREMS]
        r = subprocess.run([lean, "--stdin"], cwd=ws, env=lean_env(ws), text=True,
                           capture_output=True, timeout=1800,
                           input="import Generators.Negatives\n" +
                                 "".join(f"#print axioms {n}\n" for n in names))
        self.assertEqual(r.returncode, 0, (r.stdout + r.stderr)[-4000:])
        reports = [c for c in re.split(r"(?m)^'", r.stdout) if c.strip()]
        self.assertEqual(len(reports), len(names), r.stdout[-4000:])
        for n, rep in zip(names, reports):
            with self.subTest(theorem=n):
                self.assertTrue(rep.startswith(n + "'"), rep[:200])
                self.assertNotIn("sorryAx", rep)
                m = re.search(r"depends on axioms: \[([^\]]*)\]", rep)
                used = {a.strip() for a in m.group(1).split(",")} if m else set()
                self.assertTrue(m or "does not depend on any axioms" in rep, rep[:300])
                self.assertTrue(used <= {"propext", "Classical.choice", "Quot.sound"},
                                (n, used))


class Solutions(unittest.TestCase):
    """`#sigaba_task_check`: a solver's theorem of `Target F <descriptor>`, without the generator's
    modules (L18)."""

    @classmethod
    def setUpClass(cls):
        (s,) = run_commands([sample("Generators.TwoLevels", ATTACK,
                                    "Generators.TwoLevels.generate", 2, 8, 1, "01100111")])
        assert s["verdict"] == "linked", s
        cls.bits = s["descriptor"]
        lit = "[" + ", ".join("true" if c == "1" else "false" for c in cls.bits) + "]"
        other = "[" + ", ".join(["true"] * len(cls.bits)) + "]"
        ws = state["ws"]
        (ws / "Solvers").mkdir(exist_ok=True)
        body = ("open SigabaNeo.Benchmark BenchFamilies\n\n"
                "theorem solve : Target avoidAttackFamily {lit} :=\n"
                "  avoidAttack_target (by decide)\n")
        (ws / "Solvers" / "Good.lean").write_text(
            "import BenchFamilies.AvoidWord\n\n"
            "namespace Solvers.Good\n\n" + body.format(lit=lit) + "\nend Solvers.Good\n")
        (ws / "Solvers" / "Leaky.lean").write_text(
            "import Generators.TwoLevels\n\nnamespace Solvers.Leaky\n\n" + body.format(lit=lit)
            + "\nend Solvers.Leaky\n")
        (ws / "Solvers" / "WrongTarget.lean").write_text(
            "import BenchFamilies.AvoidWord\n\n"
            "namespace Solvers.WrongTarget\n\n" + body.format(lit=other)
            + "\nend Solvers.WrongTarget\n")
        (ws / "Solvers" / "Sorry.lean").write_text(
            "import BenchFamilies.AvoidWord\n\n"
            "namespace Solvers.Sorry\n\nopen SigabaNeo.Benchmark BenchFamilies\n\n"
            f"theorem solve : Target avoidAttackFamily {lit} := by sorry\n\nend Solvers.Sorry\n")
        build(ws, "Solvers.Good", "Solvers.Leaky", "Solvers.WrongTarget", "Solvers.Sorry")
        forbid = ["Generators"]
        cls.cases = {
            "good": task_check("Solvers.Good", ATTACK, cls.bits, "Solvers.Good.solve", forbid),
            "leaky": task_check("Solvers.Leaky", ATTACK, cls.bits, "Solvers.Leaky.solve", forbid),
            "wrong-target": task_check("Solvers.WrongTarget", ATTACK, cls.bits,
                                       "Solvers.WrongTarget.solve", forbid),
            "wrong-family": task_check("Solvers.Good", OTHER, cls.bits, "Solvers.Good.solve",
                                       forbid),
            "sorry": task_check("Solvers.Sorry", ATTACK, cls.bits, "Solvers.Sorry.solve", forbid),
        }
        names = list(cls.cases)
        cls.results = dict(zip(names, run_commands([cls.cases[n] for n in names],
                                                   "task-result.json")))

    def test_sampled_descriptor(self):
        self.assertEqual(self.bits, "0" + "1" + "01100111")

    def test_good(self):
        r = self.results["good"]
        self.assertEqual(r["verdict"], "solved", r)
        self.assertEqual(r["descriptor"], self.bits)

    def rejected(self, name: str, why: str):
        r = self.results[name]
        self.assertEqual(r["verdict"], "rejected", r)
        self.assertIn(why, r["report"])

    def test_rejected(self):
        self.rejected("leaky", "forbidden module Generators.TwoLevels")
        self.rejected("wrong-target", "is not SigabaNeo.Benchmark.Target")
        self.rejected("wrong-family", "is not SigabaNeo.Benchmark.Target")
        self.rejected("sorry", "sorryAx")
        self.assertEqual(self.results["sorry"]["file"]["verdict"], "rejected")


if __name__ == "__main__":
    unittest.main()
