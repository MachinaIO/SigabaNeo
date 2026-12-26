"""Rejection and binding tests for the public submission command."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

import sigaba_statement as ST  # noqa: E402
sys.path.insert(0, str(ROOT / "tests"))
from prepare_example import prepare  # noqa: E402

PRELUDE = """import SigabaNeoDSL.Tests.Examples

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

axiom uncertified : True
theorem dependsOnAxiom : True := uncertified
theorem placeholder : True := by sorry

sigaba primitive Configured where
  slots
    tag : ℕ
  given (unary tag)
  algorithms
    Echo () → (out : Bits)
  requirement Good := True

sigaba problem Fixed : Example where
  Msg := Bool
  implementation := ?
  assumptions
    A := ToyLWE
      m := κ
      k := κ
      q := 0
      strength growth(2 ^ κ)
  oracles
    RO := RandomOracle
      ℓ := fun _ => 1

"""

EXAMPLE = """sigaba submission Candidate : Fixed where
  implementation := idleGraph
  Simple assumes nothing
  Other assumes A
  proof
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

"""


class Submission(unittest.TestCase):
    def test_rejected_declarations(self):
        # Compile all cases together. A passing control rules out a broken fixture.
        proof = EXAMPLE[EXAMPLE.index("  proof"):]
        simple = "  Simple assumes nothing\n"
        cases = [
            ("control", "", "", None),
            ("resized", "assumes A", "assumes A at size 2 * κ with growth(2 ^ (2 * κ))", None),
            ("manual", "  proof", "  proof\n    valid := by\n      intro i\n      cases i\n"
             "      · exact fun _ h => (List.not_mem_nil h).elim\n"
             "      · exact List.forall_mem_cons.mpr ⟨initial_valid _, fun _ h => (List.not_mem_nil h).elim⟩", None),
            ("explicit_graph", "  proof", "  proof\n    graph := by decide\n    deterministic := by decide", None),
            ("no_proof", proof, "", "needs a `proof` block"),
            ("no_requirement", "    Other := fun _ _ _ _ _ => trivial", "", "missing requirement proof"),
            ("no_impl", "  implementation := idleGraph", "", "needs `implementation"),
            ("no_deps", "  Other assumes A", "", "missing premise list"),
            ("unknown", "assumes A", "assumes Mystery", "does not allow assumption"),
            ("oracle", simple, "  oracles := [Mystery]\n" + simple, "does not allow oracle"),
            ("repeat", simple, "  oracles := [RO, RO]\n" + simple, "duplicate entry"),
            ("fixed", simple, "  Msg := Bits\n" + simple, "has no hole"),
            ("unfilled", "Fixed where", "SigabaNeo.DSL.Tests.Task where", "is not filled"),
            ("duplicate_proof", proof, proof * 2, "duplicate proof block"),
            ("duplicate_graph", "  proof", "  proof\n    graph := by decide\n    graph := by decide",
             "duplicate graph proof"),
            ("duplicate_det", "  proof", "  proof\n    deterministic := by decide\n"
             "    deterministic := by decide", "duplicate determinism proof"),
            ("duplicate_req", simple, "  Other assumes nothing\n", "duplicate entry"),
            ("duplicate_impl", "  implementation := idleGraph",
             "  implementation := idleGraph\n  implementation := idleGraph", "duplicate entry"),
            ("too_strong", "assumes A", "assumes A at size κ with growth(2 ^ (2 * κ))", "strength"),
            ("bad_size", "assumes A", "assumes A at size κ with growth(2 ^ (κ ^ 2))", "strength"),
            ("shaped", "assumes A", "assumes A (shape := true)", "type"),
            ("indirect", "=> trivial", "=> placeholder", "sorry"),
            ("axiom", "=> trivial", "=> dependsOnAxiom", "uncertified"),
            ("placeholder", "    Other := fun _ _ _ _ _ => trivial", "    Other := by sorry", "sorry"),
        ]
        blocks = []
        for idx, (label, old, new, message) in enumerate(cases):
            self.assertIn(old, EXAMPLE)
            block = EXAMPLE.replace(old, new).replace("Candidate", f"Candidate{idx}")
            blocks.append((label, block, message))

        problem = PRELUDE[PRELUDE.index("sigaba problem"):]
        for idx, (label, old, new, message) in enumerate([
            ("no_assumption_slot", "      q := 0", "", "missing slot"),
            ("repeat_assumption_slot", "      q := 0", "      q := 0\n      q := 1", "duplicate entry"),
            ("unexpected_slot", "      q := 0", "      unknown := 0", "has no slot"),
            ("no_oracle_slot", "      ℓ := fun _ => 1", "", "missing slot"),
            ("repeat_oracle_slot", "      ℓ :=", "      ℓ := id\n      ℓ :=", "duplicate entry"),
            ("wrong_kind", "RO := RandomOracle", "RO := ToyLWE", "expected a `sigaba oracle`"),
            ("no_strength", "      strength growth(2 ^ κ)", "", "missing strength"),
            ("two_strengths", "      strength", "      strength growth(κ ^ 2)\n      strength", "duplicate strength"),
            ("bad_alias", "RO :=", "A :=", "duplicate entry"),
            ("missing_slot", "  Msg := Bool", "", "neither filled nor a hole"),
            ("unknown_hole", "Msg := Bool", "Msg := Bool\n  OtherSlot := ?", "has no slot"),
            ("cost_hole", "  assumptions", "  cost Echo := ?\n  assumptions", "remove the cost hole"),
            ("internal_oracles", "  assumptions", "  sgbOracles := []\n  assumptions", "oracles` block"),
            ("missing_impl_hole", "  implementation := ?", "", "implementation := ?"),
        ]):
            self.assertIn(old, problem)
            block = problem.replace(old, new).replace("Fixed", f"BadProblem{idx}")
            blocks.append((label, block, message))

        # A primitive configuration must be fixed in the problem, even if it
        # could have been deferred as an ordinary primitive slot.
        for key, setting in [("setting_hole", "tag := ?"), ("setting_missing", "")]:
            block = f"""sigaba problem Bad_{key} : Configured where
  {setting}
  implementation := ?

"""
            blocks.append((key, block, "slot `tag`"))

        blocks += [
            ("duplicate_slot", "sigaba primitive DuplicateSlot where\n"
                "  slots\n    tag : ℕ\n    tag : ℕ\n  given (unary tag)\n"
                "  algorithms\n    Echo () → (word : Bits)\n\n", "duplicate entry"),
            ("type_conflict", "sigaba primitive ConflictingSlot where\n"
                "  slots\n    tag : ℕ\n  types\n    tag\n  given (unary tag)\n"
                "  algorithms\n    Echo () → (word : Bits)\n\n", "both `slots` and `types`"),
        ]
        src = PRELUDE
        ranges = []
        for label, block, message in blocks:
            start = src.count("\n") + 1
            src += block + "\n"
            ranges.append((label, start, src.count("\n"), message))
        result = subprocess.run(["lake", "env", "lean", "--json", "--stdin"], cwd=ROOT, text=True,
                                input=src, capture_output=True)
        self.assertEqual(result.returncode, 1, result.stderr or result.stdout)
        messages = [json.loads(line) for line in result.stdout.splitlines()]
        errors = [m for m in messages if m["severity"] == "error"]
        self.assertTrue(errors, result.stdout)
        self.assertFalse([m for m in errors if m["pos"]["line"] < ranges[0][1]])
        for label, start, end, expected in ranges:
            with self.subTest(label=label):
                got = [m["data"] for m in errors if start <= m["pos"]["line"] <= end]
                if expected is None:
                    self.assertEqual(got, [])
                else:
                    self.assertIn(expected, "\n".join(got).lower())

    def test_no_external_parameters(self):
        # Each header, including implicit and instance binders. The positive
        # examples in the imported module use algorithm and game inputs freely.
        src = "import SigabaNeoDSL.Tests.Examples\nopen SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests\n"
        bad = ["sigaba primitive BadP (n : ℕ) where",
               "sigaba assumption BadA (p : ℕ) where",
               "sigaba oracle BadO (ℓ : ℕ → ℕ) where",
               "sigaba problem BadX {n : ℕ} : Example where",
               "sigaba submission BadU [Nonempty ℕ] : Task where",
               "sigaba submission BadApply : Task 2 where"]
        lines = []
        for header in bad:
            lines.append(src.count("\n") + 1)
            src += header + "\n"
        section = src.count("\n") + 1
        src += """section
variable (externalSize : ℕ)
sigaba primitive Captured where
  given (unary externalSize)
  algorithms
    Echo () → (out : Bits)
  requirement Good := True
end
"""
        result = subprocess.run(["lake", "env", "lean", "--json", "--stdin"], cwd=ROOT, text=True,
                                input=src, capture_output=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        errors = [m for m in map(json.loads, result.stdout.splitlines()) if m["severity"] == "error"]
        for line, header, token in zip(lines, bad, ("(", "(", "(", "{", "[", "2")):
            with self.subTest(header=header):
                # Lean may include the whitespace immediately before the rejected token.
                column = header.index(token)
                self.assertTrue(any(m["pos"]["line"] == line and
                                    m["pos"]["column"] <= column < m["endPos"]["column"] and
                                    "unexpected" in m["data"].lower() for m in errors), errors)
        self.assertTrue(any(m["pos"]["line"] >= section and "externalSize" in m["data"]
                            for m in errors), errors)

    def test_legacy_register_removed(self):
        old = ("import SigabaNeoDSL.Tests.Examples\n"
               "open SigabaNeo.DSL SigabaNeo.DSL.Tests\n"
               "sigaba register Legacy\n"
               "  strength growth(2 ^ κ)\n"
               "  at size κ := ToyLWE κ κ 2\n")
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True,
                                input=old, capture_output=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("unexpected identifier", result.stdout)
        self.assertIn("'submission'", result.stdout)

    def test_public_theorem_with_gate(self):
        result = ST.check_dsl_submission(
            ["SigabaNeoDSL.Tests.Examples"], "SigabaNeo.DSL.Tests.Answer")
        self.assertEqual(result["verdict"], "verified", result["report"])
        self.assertEqual(result["outcome"], "proved")
        self.assertEqual(result["submissionTheorem"], "SigabaNeo.DSL.Tests.Answer")
        self.assertGreater(result["replayedModules"], 2)
        self.assertEqual(result["hypothesisAxioms"], [])
        self.assertEqual(result["referencedHypotheses"], [])

    def test_unrelated_theorem_is_not_a_submission(self):
        with tempfile.TemporaryDirectory(prefix="sigaba-fake-") as tmp:
            project = prepare(Path(tmp) / "external")
            (project / "ExampleProject/Result.lean").write_text(
                "import SigabaNeo.Trusted.Submission\n"
                "def Fake.data := true\ndef Fake.target : Prop := True\n"
                "theorem Fake : Fake.target := True.intro\n")
            result = ST.check_dsl_submission(["ExampleProject.Result"], "Fake", project=project)
        self.assertEqual(result["verdict"], "rejected", result)
        self.assertEqual(result["phase"], "binding")
        self.assertIn("expected a closed submission", result["report"])
