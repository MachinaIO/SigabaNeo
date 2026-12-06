import PE.ExpLUT.Family.Submission
import PE.ExpLUT.Family.SetupLower
import PE.ExpLUT.Family.KeyGatherPublic

/-! # ExpLUT predicate encryption for the width-eight branching-program family -/
namespace AdvancedEncryption.ExpLUT.Sub
open SigabaNeo AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

noncomputable def submission (t : Growth) : Submission (primitive w8) Family.registry :=
  Family.submission t

theorem valid_submission (t : Growth) :
    (submission t).Valid (Registry.initial fun (_ : Unit) => Family.assumption) :=
  Family.valid t

theorem spec_iff_tight_cost (t : Growth) :
    Spec (primitive w8) Family.registry (submission t) ↔
      TightCost (fun n => cost (linearUseParams n) (Family.implementation n)) t :=
  Family.spec_iff_tight_cost t

/-- The public Setup includes the clock, header translation and transition table. -/
theorem tight_public_setup : TightCost (fun n => ((Family.implementation n).machine .setup).cost)
    (.polynomial 17 (by decide)) := by
  apply TightCost.of_polynomial _ (Family.public_setup_degree.costLe (by decide)) 1
  exact Filter.Eventually.of_forall fun n => by
    rw [one_mul]
    convert (show (n : ℝ)^17 ≤ (((Family.implementation n).machine .setup).cost : ℝ) by
      exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ n) 17).trans (Family.public_setup_lower n)) using 1
    norm_num

open Family AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyCore SigabaNeo.Tape in
/-- The correction scans are charged to KeyGen and hence to the public implementation. -/
theorem key_correction_lower (n : ℕ) :
    (n+1)^18 ≤ ((Family.implementation n).machine .keyGen).time := by
  have internal : (n+1)^18 ≤ ((internalImpl n).machine .keyGen).time := by
      let D := dims n
      let s := keyInputBound D predLen
      change _ ≤ XProg.totalTimeB (keyGuardP D (boxBits n) (acceptRadius n) s) 0 0 s
      exact (key_guard_correction_lower n _ _ _ _).trans
        ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have publicClock : ((Family.internalImpl n).machine .keyGen).time ≤
      ((Family.implementation n).machine .keyGen).time := by
    change _ ≤ (Machine.andThenLin _ _).time
    rw [Machine.time_andThenLin]; omega
  exact internal.trans publicClock

theorem charged_key_correction_lower (n : ℕ) :
    (n+1)^18 ≤ cost (familyParams n) (Family.implementation n) :=
  (key_correction_lower n).trans (by simp only [PE.cost, familyParams,Nat.one_mul]; omega)

/-- Every certified total covers the degree-seventeen Setup. -/
theorem setup_rate_le {t : Growth} (spec : Spec (primitive w8) Family.registry (submission t)) :
    Growth.polynomial 17 (by decide) ≤ t := by
  apply tight_public_setup.le_of_upper
  intro ε hε
  filter_upwards [((spec_iff_tight_cost t).mp spec).upper ε hε] with n hn
  apply le_trans _ hn
  exact_mod_cast (show ((Family.implementation n).machine .setup).cost ≤
    cost (linearUseParams n) (Family.implementation n) from by
    simp only [PE.cost, linearUseParams, familyParams, Machine.cost]; omega)

/-- Bounds on the full linear-use workload at every index. -/
theorem total_cost_bounds : ∃ C : ℕ, ∀ n,
    n^19 ≤ cost (linearUseParams n) (Family.implementation n) ∧
    cost (linearUseParams n) (Family.implementation n) ≤ C*(n+1)^19 :=
  linearUse_bounds Family.cost_degree fun n =>
    (Nat.pow_le_pow_left (Nat.le_succ n) 18).trans (key_correction_lower n)

theorem tight_public_cost :
    TightCost (fun n => cost (linearUseParams n) (Family.implementation n))
      (.polynomial 19 (by decide)) :=
  tight_of_cost_bounds (d := 19) (by decide) total_cost_bounds

/-- The public cost has a unique rate among submissions for this implementation. -/
theorem certified_degree {t : Growth} (spec : Spec (primitive w8) Family.registry (submission t)) :
    t = Growth.polynomial 19 (by decide) :=
  ((spec_iff_tight_cost t).mp spec).unique tight_public_cost

theorem degree_nineteen_spec :
    Spec (primitive w8) Family.registry (submission (.polynomial 19 (by decide))) :=
  (spec_iff_tight_cost _).mpr tight_public_cost

end AdvancedEncryption.ExpLUT.Sub
