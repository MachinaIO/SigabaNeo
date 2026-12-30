"""Regression checks for deterministic string generation."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sigaba_statement as ST  # noqa: E402


class TestStatementGenerator(unittest.TestCase):
    def test_deterministic_submission_and_attack(self):
        d1, s1 = ST.generate_submission(
            ["Tutorial.P", "Tutorial.Impl"], "P", "R", "as", "u"
        )
        d2, s2 = ST.generate_submission(
            ["Tutorial.P", "Tutorial.Impl"], "P", "R", "as", "u"
        )
        self.assertEqual((d1, s1), (d2, s2))
        self.assertIn("SigabaNeo.Submission.Goal (P) (as) ((u) : SigabaNeo.Submission (P) (R))", s1)
        decl, src = ST.generate_dsl_submission(["Example"], "Example.Solution")
        self.assertIn("SigabaNeo.Submission.Goal _ _ Example.Solution.data", src)
        self.assertIn(f"example : {decl} := Example.Solution", src)
        with self.assertRaises(ValueError):
            ST.generate_dsl_submission(["Example"], "Example.Solution\n#check True")

        da, sa = ST.generate_attack(["Tutorial.A"], "A", "shape0", "SigabaNeo.Size.polynomial 2 (by decide)")
        self.assertTrue(da.startswith("Target_Attack_"))
        self.assertIn("(A).Attack (shape0) ((SigabaNeo.Size.polynomial 2 (by decide)) : SigabaNeo.Size .bound)", sa)

        dr, sr = ST.generate_refute_premise(["Tutorial.A"], "A", "shape0", "SigabaNeo.Size.linearExponent")
        self.assertTrue(dr.startswith("Target_Refute_"))
        self.assertIn("¬ (A).HardAt (shape0) ((SigabaNeo.Size.linearExponent) : SigabaNeo.Size .bound)", sr)

        bc = ST.generate_bind_check(["Tutorial.T"], da, ST.attack_expr("A", "shape0", "SigabaNeo.Size.polynomial 2 (by decide)"), "SigabaNeo.Trusted.Assumption")
        self.assertIn(f"example : ({da} : Prop) =", bc)
        self.assertIn(":= rfl", bc)

    def test_unicode_names_and_bind_check_usage(self):
        decl, src = ST.generate_dsl_submission(["Example.Result'"], "Example.answer₀")
        self.assertIn("import Example.Result'", src)
        self.assertIn("Example.answer₀.data", src)
        self.assertTrue(decl.startswith("Target_Submission_"))
        with self.assertRaises(SystemExit) as cm:
            ST.main(["bind-check", "--import", "Example", "--candidate", "C", "--target-kind", "attack"])
        self.assertEqual(cm.exception.code, 2)
