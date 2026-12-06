import PE.BranchingProgram
import SigabaNeoStd.Machines.Prog.FamilyCost

namespace AdvancedEncryption.PE.BranchingProgram
open SigabaNeo

theorem linearUse_upper {I : ℕ → Impl sig} {d : ℕ}
    (upper : PolyCost (fun n => cost (familyParams n) (I n)) d) :
    PolyCost (fun n => cost (linearUseParams n) (I n)) (d+1) := by
  obtain ⟨C, hc⟩ := upper
  refine ⟨C, fun n => ?_⟩
  calc
      cost (linearUseParams n) (I n) ≤ (n+1) * cost (familyParams n) (I n) := by
        simp only [cost, linearUseParams, familyParams, Nat.one_mul, Nat.add_mul, Nat.mul_add]
        omega
      _ ≤ (n+1) * (C * (n+1)^d) := Nat.mul_le_mul_left _ (hc n)
      _ = _ := by rw [pow_succ]; ring

theorem linearUse_bounds {I : ℕ → Impl sig} {d : ℕ}
    (upper : PolyCost (fun n => cost (familyParams n) (I n)) d)
    (key : ∀ n, n^d ≤ ((I n).machine .keyGen).time) :
    ∃ C, ∀ n, n^(d+1) ≤ cost (linearUseParams n) (I n) ∧
      cost (linearUseParams n) (I n) ≤ C*(n+1)^(d+1) := by
  obtain ⟨C, hc⟩ := linearUse_upper upper
  refine ⟨C, fun n => ⟨?_, hc n⟩⟩
  rw [pow_succ']
  exact (Nat.mul_le_mul_left n (key n)).trans (by dsimp [cost, linearUseParams]; omega)

theorem tight_of_cost_bounds {f : ℕ → ℕ} {d : ℕ} (hd : 0 < d)
    (h : ∃ C : ℕ, ∀ n, n^d ≤ f n ∧ f n ≤ C*(n+1)^d) :
    TightCost f (.polynomial d (by exact_mod_cast hd)) := by
  obtain ⟨C, h⟩ := h
  have upper : PolyCost f d := ⟨C, fun n => (h n).2⟩
  apply TightCost.of_polynomial _ (upper.costLe hd) 1
  apply Filter.Eventually.of_forall
  intro n
  simpa using (show (n : ℝ)^d ≤ (f n : ℝ) by exact_mod_cast (h n).1)

end AdvancedEncryption.PE.BranchingProgram
