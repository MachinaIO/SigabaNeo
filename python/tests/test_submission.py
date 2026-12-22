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
from sigaba_neo import Claim, verify  # noqa: E402

PRELUDE = """import SigabaNeoDSL.Tests.Examples

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

axiom uncertified : True
theorem dependsOnAxiom : True := uncertified
theorem placeholder : True := by sorry

theorem justUpper (c : ℕ → Fin 0 × List Bool → ℕ) :
    CostLe (fun κ => ((idleImpl 0 κ).machine .Echo).executionCost (c κ)) growth(κ ^ 2) := by
  obtain ⟨K,h⟩ := idle_cost c
  intro ε he
  exact (h.and (CostLe.const K growth(κ ^ 2) ε he)).mono fun _ hx =>
    le_trans (Nat.cast_le.mpr hx.1.2) hx.2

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
  cost Echo := ?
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
  implementation := idleImpl 0
  cost
    Echo := bounded
  Simple assumes nothing
  Other assumes A
  proof
    Simple := fun _ _ _ _ => trivial
    Other := fun _ _ _ _ => trivial
    cost Echo := idle_cost Candidate.data.oracle.queryCost

"""


class Submission(unittest.TestCase):
    def test_rejected_declarations(self):
        # Compile all cases together. A passing control rules out a broken fixture.
        proof = EXAMPLE[EXAMPLE.index("  proof"):]
        cost = EXAMPLE[EXAMPLE.index("    cost Echo"):]
        cases = [
            ("control", "", "", None),
            ("resized", "assumes A", "assumes A at size 2 * κ with growth(2 ^ (2 * κ))", None),
            ("manual", "  proof", "  proof\n    valid := by\n      intro i\n      cases i\n"
             "      · exact fun _ h => (List.not_mem_nil h).elim\n"
             "      · exact List.forall_mem_cons.mpr ⟨initial_valid _, fun _ h => (List.not_mem_nil h).elim⟩", None),
            ("no_proof", proof, "", "needs a `proof` block"),
            ("no_requirement", "    Other := fun _ _ _ _ => trivial", "", "missing requirement proof"),
            ("no_cost", cost, "", "missing cost proof"),
            ("no_impl", "  implementation := idleImpl 0", "", "needs `implementation"),
            ("no_deps", "  Other assumes A", "", "missing premise list"),
            ("unknown", "assumes A", "assumes Mystery", "does not allow assumption"),
            ("oracle", "  cost\n", "  oracles := [Mystery]\n  cost\n", "does not allow oracle"),
            ("repeat", "  cost\n", "  oracles := [RO, RO]\n  cost\n", "duplicate entry"),
            ("fixed", "  cost\n", "  Msg := Bits\n  cost\n", "has no hole"),
            ("unfilled", "Fixed where", "SigabaNeo.DSL.Tests.Task where", "is not filled"),
            ("wrong_key", "    cost Echo", "    cost Encrypt", "unknown cost proof"),
            ("duplicate_cost_proof", cost, cost * 2, "duplicate entry"),
            ("duplicate_proof", proof, proof * 2, "duplicate proof block"),
            ("duplicate_req", "  Simple assumes nothing", "  Other assumes nothing", "duplicate entry"),
            ("duplicate", "    Echo := bounded", "    Echo := bounded\n    Echo := bounded", "duplicate entry"),
            ("too_strong", "assumes A", "assumes A at size κ with growth(2 ^ (2 * κ))", "strength"),
            ("wrong_rate", "Echo := bounded", "Echo := growth(κ ^ 2)", "type"),
            ("bad_size", "assumes A", "assumes A at size κ with growth(2 ^ (κ ^ 2))", "strength"),
            ("shaped", "assumes A", "assumes A (shape := true)", "type"),
            ("upper_only", "", "", "costle"),
            ("indirect", "=> trivial", "=> placeholder", "sorry"),
            ("axiom", "=> trivial", "=> dependsOnAxiom", "uncertified"),
            ("placeholder", cost, "    cost Echo := by sorry\n", "sorry"),
        ]
        blocks = []
        for idx, (label, old, new, message) in enumerate(cases):
            self.assertIn(old, EXAMPLE)
            block = EXAMPLE.replace(old, new).replace("Candidate", f"Candidate{idx}")
            if label == "upper_only":
                block = block.replace("Echo := bounded", "Echo := growth(κ ^ 2)").replace(
                    "cost Echo := idle_cost", "cost Echo := justUpper")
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
            ("missing_cost_hole", "  cost Echo := ?", "", "missing cost hole"),
            ("empty_cost_hole", "  assumptions", "  cost := ?\n  assumptions", "algorithm name"),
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
  cost Echo := ?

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
            ["SigabaNeoStd.Examples.RegevPKE.Submission"], "SigabaNeo.Examples.RegevPKE.Regev")
        self.assertEqual(result["verdict"], "verified", result["report"])
        self.assertEqual(result["outcome"], "proved")
        self.assertEqual(result["submissionTheorem"], "SigabaNeo.Examples.RegevPKE.Regev")
        self.assertGreater(result["replayedModules"], 2)
        self.assertEqual(result["hypothesisAxioms"], [])
        self.assertEqual(result["referencedHypotheses"], [])

    def test_unrelated_theorem_is_not_a_submission(self):
        # The ordinary claim is true. Naming the proof and defining .target
        # and .data are insufficient to submit it as a solution.
        with tempfile.TemporaryDirectory(prefix="sigaba-fake-") as tmp:
            claim = Path(tmp) / "claim"
            (claim / "Definitions").mkdir(parents=True)
            (claim / "Definitions" / "Def_Fake.lean").write_text(
                "def Fake.data := true\ndef Fake.target : Prop := True\n"
                "theorem Fake : Fake.target := True.intro\ndef Target : Prop := True\n")
            (claim / "claim.json").write_text(json.dumps({
                "target": "Target", "hypotheses": [], "submissionTheorem": "Fake",
            }))
            src = "import Definitions.Def_Fake\n\ntheorem Claim.proof : Target := Fake\n"
            result = verify(Path(tmp) / "verify", Claim.load(claim), {"Claim.lean": src})
        self.assertEqual(result["verdict"], "rejected", result)
        self.assertIn("expected a closed submission", result["report"])
