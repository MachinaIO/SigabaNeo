import AssumptionLedger.Attacks.Unconditional
import SigabaNeoStd.AssumptionHash
import Lean

/-!
# Append-only lattice assumption ledger

Registers the frozen lattice assumption families (`LWE`, `RingLWE`, `ModuleLWE` decision and search,
and `CircularRingLWE` decision) together with:
* their frozen canonical value hashes (`definitionHash`, verified at compile time against
  `SigabaNeoStd.AssumptionHash`);
* their append-only attack lists (unconditional secret-guessing proofs with `heuristics = []`, and
  conditional proofs under `approvedHeuristics`: classical BKZ sieving, quantum BKZ sieving,
  Arora–Ge algebraic linearization, and Coded-BKW).

Only append new entries to the end of an assumption's `entries` list; never delete or modify
existing entries.
-/

namespace AssumptionLedger

open SigabaNeo SigabaNeo.Lattices.Schedules
open AssumptionLedger.Attacks.Unconditional

/-! ### Compile-time canonical hash macro -/

open Lean Elab Term Meta in
/-- Compute the canonical definition hash of a `FrozenFamily` constant at elaboration time so the
ledger pins the exact normalized value hash of `SigabaNeoStd`. -/
elab "frozen_hash% " id:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo id
  let shapeExpr := mkApp (mkConst ``FrozenFamily.Shape) (mkConst c)
  let probExpr := mkApp (mkConst ``FrozenFamily.problem) (mkConst c)
  let h ← AssumptionHash.hashShapeAndProblem shapeExpr probExpr
  return mkStrLit h

/-! ### Attack entry lists (append-only) -/

noncomputable def lweDecisionEntries :
    List (AttackEntry approvedHeuristics lweDecision.Shape lweDecision.problem) :=
  [ { id := "lwe.decision.bkz_classical_sieve"
      name := "Primal/dual BKZ with classical BDGL16 sieving"
      citation := "Becker-Ducas-Gama-Laarhoven 2016; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_classical_sieve"]
      cost := fun θ => bkzClassicalCost θ.profile
      proof := fun ⟨h, _⟩ => h.lweDecision },
    { id := "lwe.decision.bkz_quantum_sieve"
      name := "Primal/dual BKZ with quantum sieving"
      citation := "Laarhoven 2015; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_quantum_sieve"]
      cost := fun θ => bkzQuantumCost θ.profile
      proof := fun ⟨h, _⟩ => h.lweDecision },
    { id := "lwe.decision.arora_ge"
      name := "Arora-Ge algebraic linearization"
      citation := "Arora-Ge 2011"
      heuristics := ["lattice.arora_ge"]
      cost := fun θ => aroraGeCost θ.profile
      proof := fun ⟨h, _⟩ => h.lweDecision },
    { id := "lwe.decision.bkw"
      name := "Coded-BKW combinatorial reduction"
      citation := "Blum-Kalai-Wasserman 2003; Kirchner-Fouque 2015"
      heuristics := ["lattice.bkw"]
      cost := fun θ => bkwCost θ.profile
      proof := fun ⟨h, _⟩ => h.lweDecision } ]

noncomputable def lweSearchEntries :
    List (AttackEntry approvedHeuristics lweSearch.Shape lweSearch.problem) :=
  [ { id := "lwe.search.zero_secret_guess"
      name := "Unconditional zero-secret search witness"
      citation := "Elementary secret-space lower bound (kernel-proved)"
      heuristics := []
      cost := fun θ => secretGuessCost θ.secretMode θ.profile
      proof := fun _ => lweSearch_broken },
    { id := "lwe.search.bkz_classical_sieve"
      name := "Primal/dual BKZ with classical BDGL16 sieving"
      citation := "Becker-Ducas-Gama-Laarhoven 2016; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_classical_sieve"]
      cost := fun θ => bkzClassicalCost θ.profile
      proof := fun ⟨h, _⟩ => h.lweSearch },
    { id := "lwe.search.bkz_quantum_sieve"
      name := "Primal/dual BKZ with quantum sieving"
      citation := "Laarhoven 2015; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_quantum_sieve"]
      cost := fun θ => bkzQuantumCost θ.profile
      proof := fun ⟨h, _⟩ => h.lweSearch },
    { id := "lwe.search.arora_ge"
      name := "Arora-Ge algebraic linearization"
      citation := "Arora-Ge 2011"
      heuristics := ["lattice.arora_ge"]
      cost := fun θ => aroraGeCost θ.profile
      proof := fun ⟨h, _⟩ => h.lweSearch },
    { id := "lwe.search.bkw"
      name := "Coded-BKW combinatorial reduction"
      citation := "Blum-Kalai-Wasserman 2003; Kirchner-Fouque 2015"
      heuristics := ["lattice.bkw"]
      cost := fun θ => bkwCost θ.profile
      proof := fun ⟨h, _⟩ => h.lweSearch } ]

noncomputable def ringLWEDecisionEntries :
    List (AttackEntry approvedHeuristics ringLWEDecision.Shape ringLWEDecision.problem) :=
  [ { id := "ring_lwe.decision.bkz_classical_sieve"
      name := "Primal/dual BKZ with classical BDGL16 sieving"
      citation := "Becker-Ducas-Gama-Laarhoven 2016; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_classical_sieve"]
      cost := fun θ => bkzClassicalCost θ.profile
      proof := fun ⟨h, _⟩ => h.ringLWEDecision },
    { id := "ring_lwe.decision.bkz_quantum_sieve"
      name := "Primal/dual BKZ with quantum sieving"
      citation := "Laarhoven 2015; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_quantum_sieve"]
      cost := fun θ => bkzQuantumCost θ.profile
      proof := fun ⟨h, _⟩ => h.ringLWEDecision },
    { id := "ring_lwe.decision.arora_ge"
      name := "Arora-Ge algebraic linearization"
      citation := "Arora-Ge 2011"
      heuristics := ["lattice.arora_ge"]
      cost := fun θ => aroraGeCost θ.profile
      proof := fun ⟨h, _⟩ => h.ringLWEDecision },
    { id := "ring_lwe.decision.bkw"
      name := "Coded-BKW combinatorial reduction"
      citation := "Blum-Kalai-Wasserman 2003; Kirchner-Fouque 2015"
      heuristics := ["lattice.bkw"]
      cost := fun θ => bkwCost θ.profile
      proof := fun ⟨h, _⟩ => h.ringLWEDecision } ]

noncomputable def ringLWESearchEntries :
    List (AttackEntry approvedHeuristics ringLWESearch.Shape ringLWESearch.problem) :=
  [ { id := "ring_lwe.search.zero_secret_guess"
      name := "Unconditional zero-secret search witness"
      citation := "Elementary secret-space lower bound (kernel-proved)"
      heuristics := []
      cost := fun θ => secretGuessCost θ.secretMode θ.profile
      proof := fun _ => ringLWESearch_broken },
    { id := "ring_lwe.search.bkz_classical_sieve"
      name := "Primal/dual BKZ with classical BDGL16 sieving"
      citation := "Becker-Ducas-Gama-Laarhoven 2016; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_classical_sieve"]
      cost := fun θ => bkzClassicalCost θ.profile
      proof := fun ⟨h, _⟩ => h.ringLWESearch },
    { id := "ring_lwe.search.bkz_quantum_sieve"
      name := "Primal/dual BKZ with quantum sieving"
      citation := "Laarhoven 2015; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_quantum_sieve"]
      cost := fun θ => bkzQuantumCost θ.profile
      proof := fun ⟨h, _⟩ => h.ringLWESearch },
    { id := "ring_lwe.search.arora_ge"
      name := "Arora-Ge algebraic linearization"
      citation := "Arora-Ge 2011"
      heuristics := ["lattice.arora_ge"]
      cost := fun θ => aroraGeCost θ.profile
      proof := fun ⟨h, _⟩ => h.ringLWESearch },
    { id := "ring_lwe.search.bkw"
      name := "Coded-BKW combinatorial reduction"
      citation := "Blum-Kalai-Wasserman 2003; Kirchner-Fouque 2015"
      heuristics := ["lattice.bkw"]
      cost := fun θ => bkwCost θ.profile
      proof := fun ⟨h, _⟩ => h.ringLWESearch } ]

noncomputable def moduleLWEDecisionEntries :
    List (AttackEntry approvedHeuristics moduleLWEDecision.Shape moduleLWEDecision.problem) :=
  [ { id := "module_lwe.decision.bkz_classical_sieve"
      name := "Primal/dual BKZ with classical BDGL16 sieving"
      citation := "Becker-Ducas-Gama-Laarhoven 2016; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_classical_sieve"]
      cost := fun θ => bkzClassicalCost θ.profile
      proof := fun ⟨h, _⟩ => h.1 },
    { id := "module_lwe.decision.bkz_quantum_sieve"
      name := "Primal/dual BKZ with quantum sieving"
      citation := "Laarhoven 2015; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_quantum_sieve"]
      cost := fun θ => bkzQuantumCost θ.profile
      proof := fun ⟨h, _⟩ => h.1 },
    { id := "module_lwe.decision.arora_ge"
      name := "Arora-Ge algebraic linearization"
      citation := "Arora-Ge 2011"
      heuristics := ["lattice.arora_ge"]
      cost := fun θ => aroraGeCost θ.profile
      proof := fun ⟨h, _⟩ => h.1 },
    { id := "module_lwe.decision.bkw"
      name := "Coded-BKW combinatorial reduction"
      citation := "Blum-Kalai-Wasserman 2003; Kirchner-Fouque 2015"
      heuristics := ["lattice.bkw"]
      cost := fun θ => bkwCost θ.profile
      proof := fun ⟨h, _⟩ => h.1 } ]

noncomputable def moduleLWESearchEntries :
    List (AttackEntry approvedHeuristics moduleLWESearch.Shape moduleLWESearch.problem) :=
  [ { id := "module_lwe.search.zero_secret_guess"
      name := "Unconditional zero-secret search witness"
      citation := "Elementary secret-space lower bound (kernel-proved)"
      heuristics := []
      cost := fun θ => secretGuessCost θ.secretMode θ.profile
      proof := fun _ => moduleLWESearch_broken },
    { id := "module_lwe.search.bkz_classical_sieve"
      name := "Primal/dual BKZ with classical BDGL16 sieving"
      citation := "Becker-Ducas-Gama-Laarhoven 2016; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_classical_sieve"]
      cost := fun θ => bkzClassicalCost θ.profile
      proof := fun ⟨h, _⟩ => h.2.1 },
    { id := "module_lwe.search.bkz_quantum_sieve"
      name := "Primal/dual BKZ with quantum sieving"
      citation := "Laarhoven 2015; Albrecht-Player-Scott 2015"
      heuristics := ["lattice.bkz_quantum_sieve"]
      cost := fun θ => bkzQuantumCost θ.profile
      proof := fun ⟨h, _⟩ => h.2.1 },
    { id := "module_lwe.search.arora_ge"
      name := "Arora-Ge algebraic linearization"
      citation := "Arora-Ge 2011"
      heuristics := ["lattice.arora_ge"]
      cost := fun θ => aroraGeCost θ.profile
      proof := fun ⟨h, _⟩ => h.2.1 },
    { id := "module_lwe.search.bkw"
      name := "Coded-BKW combinatorial reduction"
      citation := "Blum-Kalai-Wasserman 2003; Kirchner-Fouque 2015"
      heuristics := ["lattice.bkw"]
      cost := fun θ => bkwCost θ.profile
      proof := fun ⟨h, _⟩ => h.2.1 } ]

noncomputable def circularRingLWEDecisionEntries :
    List (AttackEntry approvedHeuristics circularRingLWEDecision.Shape
      circularRingLWEDecision.problem) :=
  [ { id := "circular_ring_lwe.decision.bkz_classical_sieve"
      name := "Primal/dual BKZ with classical BDGL16 sieving"
      citation := "Becker-Ducas-Gama-Laarhoven 2016; Suegami 2026 (ePrint 2026/2539)"
      heuristics := ["lattice.bkz_classical_sieve"]
      cost := fun θ => bkzClassicalCost θ.profile
      proof := fun ⟨h, _⟩ => h.2.2 },
    { id := "circular_ring_lwe.decision.bkz_quantum_sieve"
      name := "Primal/dual BKZ with quantum sieving"
      citation := "Laarhoven 2015; Suegami 2026 (ePrint 2026/2539)"
      heuristics := ["lattice.bkz_quantum_sieve"]
      cost := fun θ => bkzQuantumCost θ.profile
      proof := fun ⟨h, _⟩ => h.2.2 },
    { id := "circular_ring_lwe.decision.arora_ge"
      name := "Arora-Ge algebraic linearization"
      citation := "Arora-Ge 2011"
      heuristics := ["lattice.arora_ge"]
      cost := fun θ => aroraGeCost θ.profile
      proof := fun ⟨h, _⟩ => h.2.2 },
    { id := "circular_ring_lwe.decision.bkw"
      name := "Coded-BKW combinatorial reduction"
      citation := "Blum-Kalai-Wasserman 2003; Kirchner-Fouque 2015"
      heuristics := ["lattice.bkw"]
      cost := fun θ => bkwCost θ.profile
      proof := fun ⟨h, _⟩ => h.2.2 } ]

/-! ### Registered `LedgerAssumption` records -/

noncomputable def lweDecisionLedger : LedgerAssumption approvedHeuristics where
  id := "LWE.Decision"
  definitionHash := "02fed0536d2b7c2f"
  family := lweDecision
  entries := lweDecisionEntries

noncomputable def lweSearchLedger : LedgerAssumption approvedHeuristics where
  id := "LWE.Search"
  definitionHash := "45510257049aecf6"
  family := lweSearch
  entries := lweSearchEntries

noncomputable def ringLWEDecisionLedger : LedgerAssumption approvedHeuristics where
  id := "RingLWE.Decision"
  definitionHash := "8769c3c88a9bd55c"
  family := ringLWEDecision
  entries := ringLWEDecisionEntries

noncomputable def ringLWESearchLedger : LedgerAssumption approvedHeuristics where
  id := "RingLWE.Search"
  definitionHash := "d621914b567fa02c"
  family := ringLWESearch
  entries := ringLWESearchEntries

noncomputable def moduleLWEDecisionLedger : LedgerAssumption approvedHeuristics where
  id := "ModuleLWE.Decision"
  definitionHash := "fab0a0b79dfb434f"
  family := moduleLWEDecision
  entries := moduleLWEDecisionEntries

noncomputable def moduleLWESearchLedger : LedgerAssumption approvedHeuristics where
  id := "ModuleLWE.Search"
  definitionHash := "9d9bdbc8a545f01f"
  family := moduleLWESearch
  entries := moduleLWESearchEntries

noncomputable def circularRingLWEDecisionLedger : LedgerAssumption approvedHeuristics where
  id := "CircularRingLWE.Decision"
  definitionHash := "a335d0caa4c3bc3b"
  family := circularRingLWEDecision
  entries := circularRingLWEDecisionEntries

/-! ### Compile-time immutability guards on frozen definition hashes -/

example : lweDecisionLedger.definitionHash =
    frozen_hash% SigabaNeo.Lattices.Schedules.lweDecision := rfl
example : lweSearchLedger.definitionHash =
    frozen_hash% SigabaNeo.Lattices.Schedules.lweSearch := rfl
example : ringLWEDecisionLedger.definitionHash =
    frozen_hash% SigabaNeo.Lattices.Schedules.ringLWEDecision := rfl
example : ringLWESearchLedger.definitionHash =
    frozen_hash% SigabaNeo.Lattices.Schedules.ringLWESearch := rfl
example : moduleLWEDecisionLedger.definitionHash =
    frozen_hash% SigabaNeo.Lattices.Schedules.moduleLWEDecision := rfl
example : moduleLWESearchLedger.definitionHash =
    frozen_hash% SigabaNeo.Lattices.Schedules.moduleLWESearch := rfl
example : circularRingLWEDecisionLedger.definitionHash =
    frozen_hash% SigabaNeo.Lattices.Schedules.circularRingLWEDecision := rfl

/-- The complete append-only list of assumptions registered in `AssumptionLedger`. -/
noncomputable def allAssumptions : List (LedgerAssumption approvedHeuristics) :=
  [ lweDecisionLedger,
    lweSearchLedger,
    ringLWEDecisionLedger,
    ringLWESearchLedger,
    moduleLWEDecisionLedger,
    moduleLWESearchLedger,
    circularRingLWEDecisionLedger ]

end AssumptionLedger
