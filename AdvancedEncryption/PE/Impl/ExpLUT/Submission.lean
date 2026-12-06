import PE.Impl.ExpLUT.Asymptotic.Submission
import PE.Impl.ExpLUT.Asymptotic.SetupLower
import PE.Impl.ExpLUT.Asymptotic.KeyGatherPublic

/-! # ExpLUT predicate encryption for the width-eight branching-program family -/
namespace AdvancedEncryption.ExpLUT.Sub
open SigabaNeo AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

noncomputable def submission (t : Growth) : Submission (primitive w8) Asymptotic.registry :=
  Asymptotic.submission t

theorem valid_submission (t : Growth) :
    (submission t).Valid (Registry.initial fun (_ : Unit) => Asymptotic.assumption) :=
  Asymptotic.valid t

theorem spec_iff_tight_cost (t : Growth) :
    Spec (primitive w8) Asymptotic.registry (submission t) ↔
      TightCost (fun n => cost (familyParams n) (Asymptotic.implementation n)) t :=
  Asymptotic.spec_iff_tight_cost t

/-- The public Setup includes the clock, header translation and transition table. -/
theorem tight_public_setup : TightCost (fun n => ((Asymptotic.implementation n).machine .setup).cost)
    (.polynomial 17 (by decide)) := by
  apply TightCost.of_polynomial _ (Asymptotic.public_setup_degree.costLe (by decide)) 1
  exact Filter.Eventually.of_forall fun n => by
    rw [one_mul]
    convert (show (n : ℝ)^17 ≤ (((Asymptotic.implementation n).machine .setup).cost : ℝ) by
      exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ n) 17).trans (Asymptotic.public_setup_lower n)) using 1
    norm_num

open Asymptotic AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyCore SigabaNeo.Tape in
/-- The correction scans are charged to KeyGen and hence to the public implementation. -/
theorem key_correction_lower (n : ℕ) :
    (n+1)^18 ≤ ((Asymptotic.implementation n).machine .keyGen).time := by
  have internal : (n+1)^18 ≤ ((internalImpl n).machine .keyGen).time := by
      let D := dims n
      let s := keyInputBound D predLen
      change _ ≤ XProg.totalTimeB (keyGuardP D (boxBits n) (acceptRadius n) s) 0 0 s
      exact (key_guard_correction_lower n _ _ _ _).trans
        ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have publicClock : ((Asymptotic.internalImpl n).machine .keyGen).time ≤
      ((Asymptotic.implementation n).machine .keyGen).time := by
    change _ ≤ (Machine.andThenLin _ _).time
    rw [Machine.time_andThenLin]; omega
  exact internal.trans publicClock

theorem charged_key_correction_lower (n : ℕ) :
    (n+1)^18 ≤ cost (familyParams n) (Asymptotic.implementation n) :=
  (key_correction_lower n).trans (by simp only [PE.cost, familyParams,Nat.one_mul]; omega)

/-- Every certified total covers the degree-seventeen Setup. -/
theorem setup_rate_le {t : Growth} (spec : Spec (primitive w8) Asymptotic.registry (submission t)) :
    Growth.polynomial 17 (by decide) ≤ t := by
  apply tight_public_setup.le_of_upper
  intro ε hε
  filter_upwards [((spec_iff_tight_cost t).mp spec).upper ε hε] with n hn
  apply le_trans _ hn
  exact_mod_cast (show ((Asymptotic.implementation n).machine .setup).cost ≤
    cost (familyParams n) (Asymptotic.implementation n) from by
    simp only [PE.cost, familyParams,Nat.one_mul,Machine.cost]; omega)

/-- Uniform two-sided bounds on the sum itself, before passing to the growth order. -/
theorem total_cost_bounds : ∃ C : ℕ, ∀ n,
    (n+1)^18 ≤ cost (familyParams n) (Asymptotic.implementation n) ∧
    cost (familyParams n) (Asymptotic.implementation n) ≤ C*(n+1)^18 := by
  obtain ⟨C,hC⟩ := Asymptotic.cost_degree
  exact ⟨C,fun n => ⟨charged_key_correction_lower n,hC n⟩⟩

/-- Both sides of the degree-18 claim charge all four public machines. -/
theorem tight_public_cost :
    TightCost (fun n => cost (familyParams n) (Asymptotic.implementation n))
      (.polynomial 18 (by decide)) := by
  apply TightCost.of_polynomial _ (Asymptotic.cost_degree.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have lower := (Nat.pow_le_pow_left (Nat.le_succ n) 18).trans (charged_key_correction_lower n)
  convert (show (n : ℝ)^18 ≤ (cost (familyParams n) (Asymptotic.implementation n) : ℝ) by
    exact_mod_cast lower) using 1 <;> norm_num

/-- The public cost has a unique rate among submissions for this implementation. -/
theorem certified_degree {t : Growth} (spec : Spec (primitive w8) Asymptotic.registry (submission t)) :
    t = Growth.polynomial 18 (by decide) :=
  ((spec_iff_tight_cost t).mp spec).unique tight_public_cost

theorem degree_eighteen_spec :
    Spec (primitive w8) Asymptotic.registry (submission (.polynomial 18 (by decide))) :=
  (spec_iff_tight_cost _).mpr tight_public_cost

end AdvancedEncryption.ExpLUT.Sub
