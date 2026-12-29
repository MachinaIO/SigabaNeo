"""Reproduction checks for archived five-field asymptotic scores."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "experiments" / "compact-pe"))

import score_pe  # noqa: E402

POLICY = dict(problem="Test.PE", order=["enc", "dec", "keyGen", "setup", "uniqueComponent"])


def circuit():
    def algorithm(name, d, e=0):
        return {"name": name, "metrics": {"work": {"order": {"d": d, "e": e}}}}

    def component(name, key, *rates):
        return {"name": name, "hash": key, "uses": [],
                "implementations": [{"orderAtUse": {"d": d, "e": e}} for d, e in rates]}

    return {
        "schema": "sigaba-circuit-report/3", "errors": [],
        "submission": {"problem": POLICY["problem"], "theorem": "Test.TestPE"},
        "algorithms": [algorithm("setup", 11), algorithm("enc", 7, 1), algorithm("keyGen", 10),
                       algorithm("Sim", 17), algorithm("dec", 9)],
        "components": [component("A", "a", (3, 2), (4, 1)), component("B", "b", (4, 2)),
                component("A2", "a", (4, 2)), component("C", "c", (2, 5))],
    }


class PEScore(unittest.TestCase):
    def test_priority_and_unique_component_sum(self):
        report = circuit()
        result = score_pe.score(report, **POLICY)
        self.assertEqual(result["rates"], [[7, 1], [9, 0], [10, 0], [11, 0], [4, 2]])
        self.assertEqual(result["uniqueIRCount"], 3)
        self.assertEqual(result["uniqueIRSum"], [
            {"d": 4, "e": 2, "count": 2}, {"d": 2, "e": 5, "count": 1}])
        self.assertEqual(result["uniqueComponents"][0]["names"], ["A", "A2"])
        report["algorithms"].reverse()
        report["components"].reverse()
        report["components"].append(report["components"][0])
        self.assertEqual(result, score_pe.score(report, **POLICY))

    def test_order_is_strict_and_exact_as_a_float(self):
        for i in range(5):
            slow = [(0, 0)] * i + [(1, 2)] + [(0, 0)] * (4 - i)
            fast = [(0, 0)] * i + [(1, 1)] + [(63, 15)] * (4 - i)
            self.assertLess(float(score_pe.pack(fast)), float(score_pe.pack(slow)))
        self.assertEqual(float(score_pe.pack([(63, 15)] * 5)), 2**50 - 1)
        for r in [(64, 0), (0, 16), (-1, 0)]:
            with self.assertRaises(ValueError):
                score_pe.pack([r] * 5)

    def test_rejects_invalid_or_unscored_inputs(self):
        for change in [
            lambda g: g.update(schema="sigaba-circuit-report/2"),
            lambda g: g["errors"].append("invalid circuit"),
            lambda g: g["submission"].update(problem="Test.Other"),
            lambda g: g["algorithms"].pop(),
            lambda g: g["algorithms"].append(g["algorithms"][0]),
            lambda g: g["components"][1].update(name="A"),
            lambda g: g["components"][1]["implementations"][0].update(orderAtUse={}),
            lambda g: g["components"].clear(),
        ]:
            report = circuit()
            change(report)
            with self.assertRaises(ValueError):
                score_pe.score(report, **POLICY)


if __name__ == "__main__":
    unittest.main()
