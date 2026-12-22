import SigabaNeo.Trusted.Machine

/-!
# Executed cost of a submitted algorithm

The pinned `MultiTapePTM.runOracle` samples exactly one private Boolean per live instruction,
including deterministic steps and instructions that issue a query. It samples nothing on
halted configurations or at zero fuel. Charge that sample one unit, and each external call
its declared price, on the same path of the actual run tree. `IsCostBounded` quantifies over
all replies, private choices and continuations. The clock is still a valid upper bound.
-/

namespace SigabaNeo.Machine
open Cslib Turing MultiTapeMachine

variable {ops : ℕ}

/-- Bound on steps and external charges together. -/
abbrev PathCostLe {α : Type} (c : Fin ops × List Bool → ℕ)
    (p : ProbOracleComp (fun _ : Fin ops × List Bool ↦ List Bool) α) (b : ℕ) : Prop :=
  OracleComp.IsCostBounded (Sum.elim (fun _ ↦ 1) c) p b

/-- One private instruction costs one unit. -/
theorem coin_cost (c : Fin ops × List Bool → ℕ) :
    PathCostLe c (ProbOracleComp.sample (ProbComp.uniform Bool)) 1 := by
  rw [PathCostLe, ProbComp.uniform, ProbOracleComp.sample_map, OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.query (Sum.inl (Fintype.card Bool - 1))

/-- The clock bounds the number of executed instructions from any configuration. -/
theorem steps_le_fuel {k : ℕ} {S : Type} {x : List Bool}
    (m : MultiTapePTM k Bool S (Fin ops)) (fuel : ℕ)
    (cfg : Config k Bool S (Fin ops) x) :
    PathCostLe (fun _ ↦ 0) (m.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun op w ↦ ProbOracleComp.query (op, w)) fuel cfg) fuel := by
  induction fuel generalizing cfg with
  | zero => rw [MultiTapePTM.runFrom_zero]; exact .pure _ _
  | succ n ih =>
    rw [MultiTapePTM.runFrom_succ]
    cases cfg.tapes.state with
    | none => exact .pure _ _
    | some state =>
      refine ((coin_cost (ops := ops) (fun _ ↦ 0)).bind (m := n) ?_).mono (by omega)
      intro bit
      cases m.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit with
      | step => exact ih _
      | query op _ =>
        have h : PathCostLe (ops := ops) (fun _ ↦ 0)
            (ProbOracleComp.query (op, (cfg.channels op).queryBuffer)) 0 :=
          OracleComp.IsCostBounded.query (Sum.inr (op, (cfg.channels op).queryBuffer))
        exact (h.bind (m := n) fun _ ↦ ih _).mono (by omega)

/-- Exact worst-case path budget, across all input words. -/
noncomputable def pathCost (A : Machine ops) (c : Fin ops × List Bool → ℕ) : ℕ :=
  sInf {b | ∀ x, PathCostLe c (A.machine.runOracle A.time x) b}

/-- The cost used for submissions. Counting the table also charges nonuniform advice. -/
noncomputable def executionCost (A : Machine ops) (c : Fin ops × List Bool → ℕ) : ℕ :=
  A.descLen + A.pathCost c

theorem pathCost_le {A : Machine ops} {c : Fin ops × List Bool → ℕ} {b : ℕ}
    (h : ∀ x, PathCostLe c (A.machine.runOracle A.time x) b) : A.pathCost c ≤ b :=
  Nat.sInf_le h

theorem pathBound (A : Machine ops) (c : Fin ops × List Bool → ℕ) (x : List Bool) :
    PathCostLe c (A.machine.runOracle A.time x) (A.time + A.oracleCost c) :=
  ((steps_le_fuel A.machine A.time (A.machine.initialConfig x)).add
    (A.oracleCost_spec c x)).of_le fun q ↦ by cases q <;> simp

/-- The least budget exists and covers every branch, including timeout paths. -/
theorem pathCost_spec (A : Machine ops) (c : Fin ops × List Bool → ℕ) (x : List Bool) :
    PathCostLe c (A.machine.runOracle A.time x) (A.pathCost c) :=
  Nat.sInf_mem (s := {b | ∀ y, PathCostLe c (A.machine.runOracle A.time y) b})
    ⟨_, A.pathBound c⟩ x

theorem executionCost_le_costWith (A : Machine ops) (c : Fin ops × List Bool → ℕ) :
    A.executionCost c ≤ A.costWith c := by
  have := pathCost_le (A.pathBound c)
  unfold executionCost costWith cost
  omega

theorem executionCost_pos (A : Machine ops) (c : Fin ops × List Bool → ℕ) :
    0 < A.executionCost c := by
  have hs : 0 < A.states := Fin.pos A.machine.initial
  unfold executionCost descLen entryBits
  positivity

theorem executionCost_eq_of_full_run (A : Machine ops) (c : Fin ops × List Bool → ℕ)
    (h0 : A.oracleCost c = 0) (h : A.time ≤ A.pathCost c) :
    A.executionCost c = A.cost := by
  have := A.executionCost_le_costWith c
  unfold costWith at this
  unfold executionCost cost at *
  omega

end SigabaNeo.Machine
