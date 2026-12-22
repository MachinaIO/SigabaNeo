"""Host cross-checks for the inputs of gaussian_certificate.py."""
from fractions import Fraction as F
from itertools import accumulate
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import gaussian_certificate as cert
from gaussian_certificate import U


def trunc(num, den):
    return (-1 if num < 0 else 1)*(abs(num)//den)


def traces(profile, header):
    grid, rounding, *digits = cert.widths(profile, header)
    yield grid, 0
    for center in (0, -1, U-1, -U, -3*U//2, 1-(1 << 60)*U):
        yield rounding, center
    d, base = (2, 4096) if profile == "calendar" else (3, 1024)
    for i in range(0, len(digits), d):
        q = int(digits[i].name.split("=")[1].split("/")[0])
        for v in (0, q//2, q-1):
            for lift in (-1, 1):
                yield digits[i], trunc(-v*U, q)
                residual = v + q*lift
                draw = -lift
                for j in reversed(range(1, d)):
                    norm = sum(base**(2*k) for k in range(j+1))
                    yield digits[i+j], trunc(residual*base**j*U, norm)
                    residual -= draw*base**j
                    draw = -draw


class CertificateTests(unittest.TestCase):
    def test_coverage(self):
        rows = cert.certificate()["profiles"]
        self.assertEqual(rows["small"], rows["smallNoisy"])
        for name, counts in (("small", 336), ("smallNoisy", 336), ("calendar", 983040)):
            self.assertEqual(sum(r["coefficient_multiplicity"] for r in rows[name][2:]), counts)
            for row in rows[name]:
                self.assertLessEqual(row["gaussianUpper_q64"][1], 1 << 12)
                self.check_intervals(row)

    def check_intervals(self, row):
        # Replay the printed dyadic witnesses, without recomputing any roots.
        variance = F(row["variance"])
        lo, hi = [F(v, 1 << 160) for v in row["sigma_interval_q160"]]
        self.assertTrue(0 < lo <= hi and lo**2 <= variance <= hi**2)
        delta = F(row["reciprocal_error_upper_q64"], U)
        for x in (lo, hi):
            self.assertLessEqual(abs(U/x - U**2//row["raw"]), delta)
        s = F(row["lattice_width_lower_q160"], 1 << 160)
        self.assertTrue(s >= 8 and s*s <= 6*variance)
        step = row["step"]
        length = row["half"]*step
        self.assertGreaterEqual(length, 12*hi)
        total = F(row["bin_total_upper_raw"], U)
        error = F(row["l1_upper_q128"], U**2)
        self.assertGreaterEqual(error, (286 + delta*length + 2*total + 2*(step > 1))
                                * length/U + (1+variance/length)/(1 << 99))
        lower = s*(1-cert.EPS) - error
        self.assertGreater(lower, 0)
        if step > 1:
            self.assertGreaterEqual(2*lower, total*step)
        abort = F(row["abort_upper"])
        self.assertEqual(abort, F(step > 1, 1 << 128))
        a, b = row["gaussianUpper_q64"]
        self.assertEqual(a, 0)
        self.assertTrue(error/s + 2*cert.EPS + abort <= F(b, U) <= cert.TARGET)

    def test_reject_changes(self):
        header = cert.generator()
        with self.assertRaises(ValueError):
            cert.check_factors(header.replace("0xffffffffffffffffULL", "0x0ULL", 1))
        with self.assertRaises(ValueError):
            list(cert.widths("smallNoisy", header.replace("= small_g;", "= small_r;")))
        factors = cert.check_factors(header)
        _, rounding, *_ = cert.widths("calendar", header)
        with self.assertRaises(ValueError):
            cert.certify(cert.Width("wrong width", rounding.raw+U, rounding.variance, 1), factors)

    def test_host_tables(self):
        header = cert.generator()
        factors = cert.check_factors(header)
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "preimage_tables.h").write_text(header)
            exe = Path(tmp, "probe")
            subprocess.run([os.getenv("CXX", "c++"), "-std=c++17", "-Wall", "-Wextra",
                            "-Werror", "-I", tmp, cert.HERE/"gaussian_probe.cpp", "-o", exe],
                           check=True)
            lines = subprocess.check_output([exe], text=True).splitlines()
        cases = [case for p in cert.PROFILES for case in traces(p, header)]
        self.assertEqual(len(cases), 453)
        for (width, center), line in zip(cases, lines, strict=True):
            neg, ch, cl, sh, sl, inv, base, step, *pairs = map(int, line.split())
            self.assertEqual(((ch*U+cl)*(-1 if neg else 1), sh*U+sl, inv, base, step),
                             (center, width.raw, U**2//width.raw, center//U, width.shape()[1]))
            expected = accumulate(cert.bins(width, center, factors))
            self.assertEqual(pairs, [x for total in expected for x in divmod(total, U)])


if __name__ == "__main__":
    unittest.main()
