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

FIXTURES = ROOT / "SigabaNeoDSL/Tests/Submission"
PRELUDE = """import SigabaNeoDSL.Tests.Submission.Configured
import SigabaNeoDSL.Tests.Submission.Fixed

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

def inputEcho : Circuit.Implementation where
  name := "nonconstant"
  buffers := [⟨"x",1,8⟩]
  algorithms := [{name := "Echo", inputs := ["x"], outputs := ["x"], body := .seq []}]

def copies : Circuit.Implementation where
  name := "copy"
  buffers := [⟨"x",1,8⟩,⟨"y",1,8⟩]
  algorithms := [⟨"Echo",["x"],["y"],.copy {buf := "y"} {buf := "x"} 1⟩]

def withHelper : Circuit.Implementation := { idleCircuit with
  algorithms := idleCircuit.algorithms ++
    [{ name := "Sim", inputs := [], outputs := [], body := .seq [] }] }

axiom uncertified : True
axiom inventedPaper : False
theorem dependsOnAxiom : True := uncertified
theorem placeholder : True := by sorry

"""

EXAMPLE = """sigaba submission Candidate : Fixed where
  implementation := idleCircuit
  costs
    Echo := 0
  Simple assumes nothing
  Other assumes A
  proof
    costs
      Echo := .of_forall fun _ ↦ rfl
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

"""


def compile_source(name: str, src: str):
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / f"{name}.lean"
        file.write_text(src)
        return subprocess.run(["lake", "env", "lean", "-R", tmp, "--json", str(file)],
                              cwd=ROOT, text=True, capture_output=True)


class Submission(unittest.TestCase):
    def test_rejected_declarations(self):
        # Compile all cases together. A passing control rules out a broken fixture.
        proof = EXAMPLE[EXAMPLE.index("  proof"):]
        simple = "  Simple assumes nothing\n"
        rows = "  costs\n    Echo := 0"
        cost_proof = "    costs\n      Echo := .of_forall fun _ ↦ rfl"
        cases = [
            ("control", "", "", None),
            ("missing_costs", rows, "", "needs a `costs` block"),
            ("missing_cost_proof", cost_proof, "", "proof block needs a `costs` block"),
            ("duplicate_costs", rows, rows + "\n" + rows, "duplicate `costs` block"),
            ("duplicate_cost_proof", cost_proof, cost_proof + "\n" + cost_proof,
             "duplicate `costs` proof block"),
            ("duplicate_parameters", rows, rows + "\n  nandParameters := .empty" * 2,
             "duplicate entry `nandparameters`"),
            ("table_instead_of_block", rows, '  costs := [("Echo", 0)]', "use a `costs` block"),
            ("duplicate_row", rows, rows + '\n    "Echo" := 0', "duplicate entry `echo`"),
            ("duplicate_proof_row", cost_proof, cost_proof + '\n      "Echo" := by rfl',
             "duplicate entry `echo`"),
            ("duplicate_binding", rows,
             "  costs\n    let z := 0\n    let z := κ\n    Echo := z", "duplicate entry `z`"),
            ("shadow_index", rows,
             "  costs\n    let κ := 0\n    Echo := κ", "cannot rebind the security parameter"),
            ("late_binding", rows, rows + "\n    let x := 1", "before the algorithm rows"),
            ("no_algorithm_rows", rows, "  costs\n    let z := 0", "needs an algorithm row"),
            ("wrong_binding_type", rows, "  costs\n    let z := true\n    Echo := z", "mismatch"),
            ("forward_binding", rows, "  costs\n    let z := laterCost\n    let laterCost := 0\n"
             "    Echo := z", "unknown identifier"),
            ("empty_name", rows, '  costs\n    "" := 0', "empty algorithm name"),
            ("unknown_proof", cost_proof, cost_proof + "\n      Extra := by rfl",
             "cost proof for unknown algorithm `extra`"),
            ("missing_proof_row", rows, rows + "\n    Sim := 0", "missing cost proof for `sim`"),
            ("wrong_name", "Echo :=", "Unknown :=", "each implementation algorithm"),
            ("missing_helper", "implementation := idleCircuit", "implementation := withHelper",
             "each implementation algorithm"),
            ("false_cost", rows, "  costs\n    Echo := 1", "mismatch"),
            ("cost_sorry", cost_proof, "    costs\n      Echo := by sorry", "sorry"),
            ("cost_axiom", cost_proof, "    costs\n      Echo := inventedPaper.elim", "inventedpaper"),
            ("resized", "assumes A", "assumes A at size 2 * κ with growth(2 ^ (2 * κ))", None),
            ("manual", "  proof", "  proof\n    valid := by\n      intro i\n      cases i\n"
             "      · exact fun _ h => (List.not_mem_nil h).elim\n"
             "      · exact List.forall_mem_cons.mpr ⟨initial_valid _, fun _ h => (List.not_mem_nil h).elim⟩", None),
            ("explicit_circuit", "  proof", "  proof\n    circuit := by decide\n    deterministic := by decide", None),
            ("no_proof", proof, "", "needs a `proof` block"),
            ("no_requirement", "    Other := fun _ _ _ _ _ => trivial", "", "missing requirement proof"),
            ("no_impl", "  implementation := idleCircuit", "", "needs `implementation"),
            ("no_deps", "  Other assumes A", "", "missing premise list"),
            ("unknown", "assumes A", "assumes Mystery", "does not allow assumption"),
            ("oracle", simple, "  oracles := [Mystery]\n" + simple, "does not allow oracle"),
            ("repeat", simple, "  oracles := [RO, RO]\n" + simple, "duplicate entry"),
            ("fixed", simple, "  Msg := Bits\n" + simple, "has no hole"),
            ("unfilled", "Fixed where", "SigabaNeo.DSL.Tests.Task where", "is not filled"),
            ("duplicate_proof", proof, proof * 2, "duplicate proof block"),
            ("empty_body_routes_input", "implementation := idleCircuit",
             "implementation := inputEcho", None),
            ("nonempty_body_needs_proof", "implementation := idleCircuit",
             "implementation := copies", "decide"),
            ("circuits_without_proof", simple, "  circuits := ?_\n" + simple, "provide both circuits"),
            ("proof_without_circuits", "  proof", "  proof\n    realized := ?_", "provide both circuits"),
            ("duplicate_circuit", "  proof", "  proof\n    circuit := by decide\n    circuit := by decide",
             "duplicate circuit proof"),
            ("duplicate_det", "  proof", "  proof\n    deterministic := by decide\n"
             "    deterministic := by decide", "duplicate determinism proof"),
            ("duplicate_req", simple, "  Other assumes nothing\n", "duplicate entry"),
            ("duplicate_impl", "  implementation := idleCircuit",
             "  implementation := idleCircuit\n  implementation := idleCircuit", "duplicate entry"),
            ("trace_control", simple, "  paper := .trace\n" + simple, None),
            ("duplicate_paper", simple, "  paper := .trace\n  paper := .trace\n" + simple, "duplicate entry"),
            ("invented_paper", simple, "  paper := False.elim inventedPaper\n" + simple, "inventedpaper"),
            ("too_strong", "assumes A", "assumes A at size κ with growth(2 ^ (2 * κ))", "strength"),
            ("bad_size", "assumes A", "assumes A at size κ with growth(2 ^ (κ ^ 2))", "strength"),
            ("shaped", "assumes A", "assumes A (shape := true)", "type"),
            ("indirect", "=> trivial", "=> placeholder", "sorry"),
            ("axiom", "=> trivial", "=> dependsOnAxiom", "uncertified"),
            ("placeholder", "    Other := fun _ _ _ _ _ => trivial", "    Other := by sorry", "sorry"),
        ]
        blocks = []
        for label, old, new, message in cases:
            self.assertIn(old, EXAMPLE)
            block = EXAMPLE.replace(old, new)
            blocks.append((label, block, message))

        # The two proofs are not interchangeable: 0 * k does not reduce to 0 for
        # a variable k. Matching by position would fail the positive case.
        helpers = EXAMPLE.replace("implementation := idleCircuit", "implementation := withHelper")
        helpers = helpers.replace(rows, """  costs
    let zero := 0
    let product := zero * κ
    "Sim" := product
    Echo := zero""")
        helpers = helpers.replace(cost_proof, cost_proof + """
      Sim := by
        filter_upwards [Filter.eventually_gt_atTop 0] with k hk
        exact (Nat.zero_mul k).symm""")
        blocks.append(("helper_first", helpers, None))
        leaked = helpers.replace("      Sim := by", "      Sim := by\n        have := product")
        blocks.append(("binding_out_of_scope", leaked, "unknown identifier"))
        swapped = helpers.replace("      Echo :=", "      Temp :=").replace(
            "      Sim :=", "      Echo :=").replace("      Temp :=", "      Sim :=")
        blocks.append(("swapped_proofs", swapped, "mismatch"))

        problem = (FIXTURES / "Fixed.lean").read_text()
        problem = problem[problem.index("sigaba problem"):problem.index("end SigabaNeo")]
        for label, old, new, message in [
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
        ]:
            self.assertIn(old, problem)
            block = problem.replace(old, new).replace("Fixed", "Candidate")
            blocks.append((label, block, message))

        # A primitive configuration must be fixed in the problem, even if it
        # could have been deferred as an ordinary primitive slot.
        for key, setting in [("setting_hole", "tag := ?"), ("setting_missing", "")]:
            block = f"""sigaba problem Candidate : Configured where
  {setting}
  implementation := ?

"""
            blocks.append((key, block, "slot `tag`"))

        blocks += [
            ("duplicate_slot", "sigaba primitive Candidate where\n"
                "  slots\n    tag : ℕ\n    tag : ℕ\n  given (unary tag)\n"
                "  algorithms\n    Echo () → (word : Bits)\n\n", "duplicate entry"),
            ("type_conflict", "sigaba primitive Candidate where\n"
                "  slots\n    tag : ℕ\n  types\n    tag\n  given (unary tag)\n"
                "  algorithms\n    Echo () → (word : Bits)\n\n", "both `slots` and `types`"),
        ]
        src = PRELUDE
        ranges = []
        for idx, (label, block, message) in enumerate(blocks):
            src += f"namespace Case{idx}\n"
            start = src.count("\n") + 1
            src += block + f"\nend Case{idx}\n"
            ranges.append((label, start, src.count("\n"), message))
        result = compile_source("Candidate", src)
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

    def test_declaration_names_match_the_file(self):
        # Check all five entry points in one named source. Qualified names cannot
        # sidestep the rule by giving only their last component the expected name.
        src = PRELUDE + """
sigaba primitive Wrong where
  given (unary κ)
  algorithms
    Echo () → (a : Bits)

sigaba problem WrongTask : Example where
  Msg := Bool
  implementation := ?

sigaba oracle Hash where
  public algorithms
    Echo (x : Bits) → (a : Bits)
  cost
    Echo := 1

sigaba assumption Guess where
  decision (b : Bool) :=
    send b

""" + EXAMPLE + EXAMPLE.replace("Candidate", "Other.Expected")
        result = compile_source("Expected", src)
        self.assertEqual(result.returncode, 1, result.stderr)
        errors = [m for m in map(json.loads, result.stdout.splitlines()) if m["severity"] == "error"]
        self.assertEqual(len(errors), 6, errors)
        for error in errors:
            self.assertIn("matching the file name", error["data"])
            self.assertIn("Expected.lean", error["data"])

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
        result = compile_source("Captured", src)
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
            ["SigabaNeoDSL.Tests.Answer"], "SigabaNeo.DSL.Tests.Answer")
        self.assertEqual(result["verdict"], "verified", result["report"])
        self.assertEqual(result["outcome"], "proved")
        self.assertEqual(result["submissionTheorem"], "SigabaNeo.DSL.Tests.Answer")
        self.assertGreater(result["replayedModules"], 2)
        self.assertEqual(result["hypothesisAxioms"], [])
        self.assertEqual(result["referencedHypotheses"], [])

    def test_unrelated_theorem_is_not_a_submission(self):
        with tempfile.TemporaryDirectory(prefix="sigaba-fake-") as tmp:
            project = prepare(Path(tmp) / "external")
            (project / "ExampleProject/EchoIdentity.lean").write_text(
                "import SigabaNeo.Trusted.Submission\n"
                "def Fake.data := true\ndef Fake.target : Prop := True\n"
                "theorem Fake : Fake.target := True.intro\n")
            result = ST.check_dsl_submission(["ExampleProject.EchoIdentity"], "Fake", project=project)
        self.assertEqual(result["verdict"], "rejected", result)
        self.assertEqual(result["phase"], "binding")
        self.assertIn("expected a closed submission", result["report"])
