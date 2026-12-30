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


def pointwise_report():
    return dict(schema="sigaba-exact-cost/1", errors=[], kappa=128,
                submission=dict(theorem="Demo.Candidate", problem="Demo.Task"),
                algorithms=[dict(name="Other", work=105), dict(name="Run", work=2**100)],
                unit="NAND", backend="submitted")


def term(*, roots=None, quasi=0, d=0, e=0, coefficient=1):
    return dict(roots=[] if roots is None else roots, logSquared=quasi,
                kappa=d, log=e, coefficient=coefficient)


def symbolic(terms, other=None):
    return dict(schema="sigaba-asymptotic-cost/1", errors=[], backend="submitted", unit="NAND",
                submission=dict(theorem="Demo.Candidate", problem="Demo.Task",
                                certificate="Demo.Candidate.nandCosts"),
                algorithms=[dict(name="Other", terms=other or []), dict(name="Run", terms=terms)])


def constant(n):
    return [term(coefficient=n)] if n else []


def dimension(name, coefficient=1, power=1):
    return dict(term(coefficient=coefficient), variables=[[name, power]])


def named(*terms, other=0, module="Demo.Dimensions"):
    data = symbolic(list(terms), constant(other))
    data["submission"]["parameters"] = dict(
        module=module, declaration="Demo.dims", rates=[dict(name=x, kappa=1, log=0) for x in ("a", "b")])
    return data


def report():
    return symbolic(constant(2**100), constant(105))


POLICY = dict(problem="Demo.Task", order=["Run", "Other"])


class ExactScore(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="registry ?# ")
        self.addCleanup(tmp.cleanup)
        self.cache = Path(tmp.name)

    def test_objective(self):
        parser = argparse.ArgumentParser(allow_abbrev=False)
        score_circuit.add_objective(parser)
        args = ["--problem", "Demo.Task", "--order", "Run, Other"]
        self.assertEqual(score_circuit.objective(parser.parse_args(args)), POLICY)
        for flag, value in zip(args[::2], args[1::2]):
            with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                parser.parse_args([*args, flag, value])
        for bad in ["", ",Other", "Run,Run", "Run:componentSum", "Other:latency", "Run, "]:
            with self.subTest(order=bad), self.assertRaises(ValueError):
                score_circuit.objective(parser.parse_args([*args[:3], bad, *args[4:]]))
        with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
            parser.parse_args([*args, "--kappa", "128"])
        with self.assertRaises(Failure):
            score_circuit.probe("Bad\n#eval 1", "Demo.Candidate", POLICY)
        self.assertIn('#nand_cost Demo.Candidate only ["Run", "Other"]',
                      score_circuit.probe("Demo", "Demo.Candidate", POLICY))

    def test_reject_pointwise_reports_and_integer_labels(self):
        with self.assertRaisesRegex(ValueError, "asymptotic"):
            score_circuit.score(pointwise_report(), cache=self.cache, **POLICY)
        with self.assertRaises(ValueError):
            score_circuit.probe("Demo", "Demo.Candidate", dict(POLICY, kappa=128))
        with self.assertRaises(ValueError):
            score_circuit.rank(self.cache, [2**100, 105])
        self.assertFalse(list(self.cache.iterdir()))

    def test_exact_rational_order_in_parallel(self):
        # Both powers round to the same binary64 number. Exact comparison still
        # ranks the larger power last, regardless of lower powers or coefficients.
        big = 2**100
        first, second = [big - 1, big, 1], [big, big + 1, 1]
        self.assertEqual(first[0] / first[1], second[0] / second[1])
        common = term(roots=[first], d=2, coefficient=big)
        points = [
            symbolic([]),
            symbolic([term()]),
            symbolic([term(e=big)]),
            symbolic([term(d=big, e=big)]),
            symbolic([term(quasi=1)]),
            symbolic([term(roots=[[1, 3, big]])]),
            symbolic([term(roots=[first], d=2, coefficient=big - 1)]),
            symbolic([common]),
            symbolic([common, term(d=1, coefficient=20)], [term(d=big)]),
            symbolic([common, term(d=1, coefficient=21)]),
            symbolic([common, term(d=1, coefficient=21)], [term()]),
            symbolic([term(roots=[first, [1, 2, 1]])]),
            symbolic([term(roots=[[*first[:2], 2]])]),
            symbolic([term(roots=[second])]),
        ]

        def label(data):
            return score_circuit.score(data, cache=self.cache, **POLICY)["score"]

        self.assertEqual(label(points[7]), 0)
        (self.cache / "task.json").write_text("{}")
        with concurrent.futures.ThreadPoolExecutor(5) as pool:
            observed = list(pool.map(label, points + points[::-1]))
        labels = list(map(label, points))
        self.assertEqual(observed, labels + labels[::-1])
        self.assertTrue(all(a < b - 1e-9 for a, b in zip(labels, labels[1:])))
        points[7]["algorithms"].reverse()
        self.assertEqual(label(points[7]), 0)

    def test_reject_ambiguous_or_noncanonical_formulas(self):
        malformed = [
            None, [None], [{}], [term(coefficient=0)], [term(coefficient=True)],
            [term(d=-1)], [term(e=0.5)], [term(roots=[[1, 0, 2]])],
            [term(roots=[[1, 2, 0]])], [term(roots=[[2, 4, 1]])],
            [term(roots=[[1, 2, 1], [2, 3, 1]])], [term(roots=[[1, 2, 1], [1, 2, 1]])],
            [term(), term(coefficient=2)], [term(), term(d=1)],
        ]
        for terms in malformed:
            with self.subTest(terms=terms), self.assertRaises(ValueError):
                score_circuit.score(symbolic(terms), cache=self.cache, **POLICY)
        for change in (lambda r: r.update(kappa=128),
                       lambda r: r["submission"].update(certificate="Demo.Other.nandCosts"),
                       lambda r: r["algorithms"][0].update(work=0),
                       lambda r: r["algorithms"].pop()):
            data = symbolic([])
            change(data)
            with self.assertRaises(ValueError):
                score_circuit.score(data, cache=self.cache, **POLICY)
        self.assertFalse(list(self.cache.iterdir()))

    def test_nand_objective(self):
        data = report()
        policy = dict(POLICY, order=["Run"])
        result = score_circuit.score(data, cache=self.cache, **policy)
        self.assertEqual(result["values"], [constant(2**100)])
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
        self.assertEqual(baseline["values"], [constant(2**100), constant(105)])
        r["algorithms"].reverse()
        self.assertEqual(score(r), baseline)
        r["algorithms"][1]["terms"] = constant(104)
        self.assertLess(score(r)["score"], baseline["score"])
        r["algorithms"][0]["terms"] = constant(2**100 + 1)
        r["algorithms"][1]["terms"] = []
        self.assertGreater(score(r)["score"], baseline["score"])
        r["algorithms"][0]["terms"] = constant(2**100 - 1)
        r["algorithms"][1]["terms"] = constant(2**300)
        self.assertLess(score(r)["score"], baseline["score"])
        self.assertEqual(score(report()), baseline)

    def test_named_powers_preserve_rounding_and_order(self):
        def label(*terms, other=0, module="Demo.Dimensions"):
            return score_circuit.score(named(*terms, other=other, module=module),
                                       cache=self.cache, **POLICY)["score"]

        a, b = dimension("a"), dimension("b")
        self.assertEqual(label(b, a), 0)
        (self.cache / "task.json").write_text("{}")
        # Neither side dominates. The SQLite insertion must fail on either side
        # of the seed, even when a lower priority algorithm favors the newcomer.
        for x in ("a", "b"):
            with self.assertRaisesRegex(ValueError, "inconclusive"):
                label(dimension(x, 2), other=1)
        self.assertEqual(label(b, a), 0)
        self.assertLess(label(a, term(coefficient=2**500)), 0)
        self.assertGreater(label(b, a, term()), 0)
        self.assertGreater(label(b, a, other=1), 0)
        self.assertGreater(label(dimension("b", 2), a), 0)
        self.assertGreater(label(term(d=2)), 0)
        self.assertLess(label(term(e=10)), 0)
        self.assertGreater(label(dimension("a", power=3)), label(term(d=2)))
        with self.assertRaisesRegex(ValueError, "changed public parameters"):
            label(b, a, module="Demo.Other")
        self.assertEqual(label(b, a), 0)

    def test_invalid_named_powers(self):
        for update in [
            lambda d: d["submission"].pop("parameters"),
            lambda d: d["submission"]["parameters"]["rates"].append(dict(name="a", kappa=1, log=0)),
            lambda d: d["submission"]["parameters"]["rates"][0].update(log=-1),
            lambda d: d["submission"]["parameters"].update(module=""),
        ]:
            data = named(dimension("a"))
            update(data)
            with self.assertRaises(ValueError):
                score_circuit.score(data, cache=self.cache, **POLICY)
        for powers in [[], [["a", 0]], [["a", True]], [["c", 1]], [["a", 1], ["a", 1]],
                       [["a", 1], ["b", 1]]]:
            with self.subTest(powers=powers), self.assertRaises(ValueError):
                score_circuit.score(named(dict(term(), variables=powers)), cache=self.cache, **POLICY)
        with self.assertRaisesRegex(ValueError, "decreasing monomials"):
            score_circuit.score(named(dimension("a"), dimension("b")), cache=self.cache, **POLICY)
        self.assertFalse(list(self.cache.iterdir()))

    def test_invalid_report_never_enters_registry(self):
        for invalidate in [
            lambda r: r.update(schema="sigaba-circuit-report/3"),
            lambda r: r.update(kappa=64),
            lambda r: r["errors"].append("invalid circuit"),
            lambda r: r["submission"].update(problem="Other.Task"),
            lambda r: r["algorithms"].pop(),
            lambda r: r["algorithms"].append(r["algorithms"][0]),
            lambda r: r["algorithms"][0].update(terms=constant(-1)),
            lambda r: r.update(unit="programSteps"),
            lambda r: r.update(backend="direct"),
            lambda r: r["algorithms"][0].update(terms=constant(1.5)),
            lambda r: r["algorithms"][0].update(name=""),
            lambda r: r["algorithms"][0].pop("terms"),
        ]:
            r = report()
            invalidate(r)
            with self.assertRaises((ValueError, KeyError)):
                score_circuit.score(r, cache=self.cache, **POLICY)
        self.assertFalse(list(self.cache.iterdir()))

    def test_concurrent_submissions_have_stable_labels(self):
        rank = lambda x: score_circuit.rank(self.cache, [constant(n) for n in x])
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
        score_circuit.rank(self.cache, [[]])
        with self.assertRaisesRegex(ValueError, "precision exhausted"):
            for point in range(150, 0, -1):
                score_circuit.rank(self.cache, [constant(point)])
        self.assertEqual(score_circuit.rank(self.cache, [[]]), 0)
