"""Small exact enumerations for the padded cutoff audit."""
from fractions import Fraction
import unittest

import cutoff_certificate as c
from gaussian_certificate import U, weight


class CutoffTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.factors = c.check_factors(c.generator())

    def test_triples(self):
        # Enumerate every offset for short bins, with no exponent partition.
        for sigma, step, half in [(3, 1, 48), (8, 8, 24), (21, 16, 24)]:
            raw = sigma * U + U // 3
            for cutoff in (0, step - 1, 6 * sigma, 1000):
                ends = [weight((i // 2 * step + i % 2) * U, raw, self.factors)
                        for i in range(2 * half)]
                prev = cumulative = 0
                exact = [0, 0]
                for i, w in enumerate(ends):
                    cumulative += w
                    cut = c.ceil_div(cumulative * U, sum(ends))
                    if w:
                        for k in range(step):
                            z = i // 2 * step + i % 2 + k
                            mass = weight(z * U, raw, self.factors)
                            coins = U if step == 1 else min(U, c.ceil_div(mass * U, w))
                            exact[z > cutoff] += (cut - prev) * (U // step) * coins
                    prev = cut
                for x, (lo, hi) in zip(exact, c.masses(raw, cutoff, self.factors)):
                    self.assertLessEqual(lo, x)
                    self.assertLessEqual(x, hi)
                    if step == 1:
                        self.assertEqual(lo, hi)

    def test_composition(self):
        for good, bad in [(0, 1), (1, 0), (3, 1), (4, 4), (8, 0)]:
            for trials in (1, 2, 7, 128):
                for count in (0, 1, 23):
                    g, b = good * U**3 // 8, bad * U**3 // 8
                    p = Fraction(1)
                    for _ in range(trials):
                        p = Fraction(bad, 8) + Fraction(8 - good - bad, 8) * p
                    for r in (1, 2, 5):
                        one, batch = c.failure_bounds([g, g], [b, b], count, trials, r)
                        for interval, exact in [(one, p**r), (batch, 1 - (1 - p**r)**count)]:
                            self.assertLessEqual(interval[0], exact)
                            self.assertLessEqual(exact, interval[1])

    def test_production_layout(self):
        result = c.certificate()
        row = result["calendar"]["extension"]
        self.assertEqual(row["calls"] * 3 * 128, 8797921738752)
        self.assertEqual(row["cutoff"], 2610114297)
        self.assertGreater(row["batch_q192"][0], c.SCALE * 84 // 100)
        self.assertLess(row["batch_q192"][1], c.SCALE * 85 // 100)
        self.assertLess(row["batch_five_q192"][1], c.SCALE >> 128)
        self.assertEqual(result["calendar"]["fresh"]["batch_q192"], [0, 0])
        self.assertEqual(result["small"]["extension"], result["smallNoisy"]["extension"])
        self.assertEqual(result["small"]["extension"]["calls"], 10144)
        self.assertEqual(result["smallNoisy"]["fresh"]["calls"], 119296)

    def test_invalid_factor(self):
        with self.assertRaises(ValueError):
            c.masses(8 * U, 1, [U] * 70)

    def test_invalid_bounds(self):
        for pair in ([0, 0], [2, 1], [-1, 1], [1, U**3 + 1]):
            with self.assertRaises(ValueError):
                c.failure_bounds(pair, [0, 0], 1)
        with self.assertRaises(ValueError):
            c.failure_bounds([1, 1], [0, 0], 1, candidates=0)


if __name__ == "__main__":
    unittest.main()
