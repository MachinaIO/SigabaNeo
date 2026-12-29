"""Exact objectives, precision and the shared score registry. No model or Lean needed."""

import argparse
import concurrent.futures
import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "experiments/nanoclimb"), str(ROOT / "python")]

import score_circuit  # noqa: E402
from sigaba_runtime import Failure  # noqa: E402


def report():
    return dict(schema="sigaba-exact-cost/1", errors=[], kappa=128,
                submission=dict(theorem="Demo.Candidate", problem="Demo.Task"),
                algorithms=[dict(name="Other", work=105), dict(name="Run", work=2**100)],
                unit="NAND", backend="submitted")


POLICY = dict(problem="Demo.Task", order=["Run", "Other"], kappa=128)


class ExactScore(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="registry ?# ")
        self.addCleanup(tmp.cleanup)
        self.cache = Path(tmp.name)

    def test_fixed_objective(self):
        parser = argparse.ArgumentParser(allow_abbrev=False)
        score_circuit.add_objective(parser)
        args = ["--problem", "Demo.Task", "--order", "Run, Other", "--kappa", "128"]
        self.assertEqual(score_circuit.objective(parser.parse_args(args)), POLICY)
        for flag, value in zip(args[::2], args[1::2]):
            with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                parser.parse_args([*args, flag, value])
        for bad in ["", ",Other", "Run,Run", "Run:componentSum", "Other:latency", "Run, "]:
            with self.subTest(order=bad), self.assertRaises(ValueError):
                score_circuit.objective(parser.parse_args([*args[:3], bad, *args[4:]]))
        with self.assertRaises(ValueError):
            score_circuit.objective(parser.parse_args([*args[:-1], "0"]))
        with self.assertRaises(Failure):
            score_circuit.probe("Bad\n#eval 1", "Demo.Candidate", POLICY)
        self.assertIn('#nand_cost Demo.Candidate at 128 only ["Run", "Other"]',
                      score_circuit.probe("Demo", "Demo.Candidate", POLICY))

    def test_nand_objective(self):
        data = report()
        policy = dict(POLICY, order=["Run"])
        result = score_circuit.score(data, cache=self.cache, **policy)
        self.assertEqual(result["values"], [2**100])
        data["algorithms"].pop(0)
        with self.assertRaisesRegex(ValueError, "missing algorithms"):
            score_circuit.score(data, cache=self.cache, **POLICY)

    def test_no_aggregate_objectives(self):
        data = dict(report(), gateKinds=1, uniqueComponent=42)
        for key in ("gateKinds", "uniqueComponent", "irSum"):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "missing algorithms"):
                score_circuit.score(data, cache=self.cache, **dict(POLICY, order=["Run", key]))
        self.assertFalse(list(self.cache.iterdir()))

    def test_lexicographic_exact_integers(self):
        def score(r):
            return score_circuit.score(r, cache=self.cache, **POLICY)
        r = report()
        baseline = score(r)
        self.assertEqual(baseline["values"], [2**100, 105])
        r["algorithms"].reverse()
        self.assertEqual(score(r), baseline)
        r["algorithms"][1]["work"] -= 1
        self.assertLess(score(r)["score"], baseline["score"])
        r["algorithms"][0]["work"] += 1
        r["algorithms"][1]["work"] = 0
        self.assertGreater(score(r)["score"], baseline["score"])
        r["algorithms"][0]["work"] -= 2
        r["algorithms"][1]["work"] = 2**300
        self.assertLess(score(r)["score"], baseline["score"])
        self.assertEqual(score(report()), baseline)

    def test_invalid_report_never_enters_registry(self):
        for invalidate in [
            lambda r: r.update(schema="sigaba-circuit-report/3"),
            lambda r: r.update(kappa=64),
            lambda r: r["errors"].append("invalid circuit"),
            lambda r: r["submission"].update(problem="Other.Task"),
            lambda r: r["algorithms"].pop(),
            lambda r: r["algorithms"].append(r["algorithms"][0]),
            lambda r: r["algorithms"][0].update(work=-1),
            lambda r: r.update(unit="programSteps"),
            lambda r: r.update(backend="direct"),
            lambda r: r["algorithms"][0].update(work=1.5),
            lambda r: r["algorithms"][0].update(name=""),
            lambda r: r["algorithms"][0].pop("work"),
        ]:
            r = report()
            invalidate(r)
            with self.assertRaises((ValueError, KeyError)):
                score_circuit.score(r, cache=self.cache, **POLICY)
        self.assertFalse(list(self.cache.iterdir()))

    def test_concurrent_submissions_have_stable_labels(self):
        rank = lambda x: score_circuit.rank(self.cache, x)
        rank([65535, 0])
        (self.cache / "task.json").write_text("{}")
        points = [(p, q) for p in [0, 1, 255, 256, 65535, 65536, 2**300] for q in [0, 2**200]]
        with concurrent.futures.ThreadPoolExecutor(8) as pool:
            observed = list(pool.map(rank, points * 2))
        labels = list(map(rank, points))
        self.assertEqual(observed, labels * 2)
        self.assertTrue(all(a < b - 1e-9 for a, b in zip(labels, labels[1:])))
        (self.cache / "ranks.sqlite3").unlink()
        with self.assertRaisesRegex(ValueError, "score registry"):
            rank([65535, 0])

    def test_no_silent_rounding_at_narrow_intervals(self):
        score_circuit.rank(self.cache, [0])
        with self.assertRaisesRegex(ValueError, "precision exhausted"):
            for point in range(150, 0, -1):
                score_circuit.rank(self.cache, [point])
        self.assertEqual(score_circuit.rank(self.cache, [0]), 0)
