import PE.ExpLUT.RunEncSteps

/-! Row-major indexing and prefix writes for the cached gadget product. -/

noncomputable section
set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.ScaleRows

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

variable {D : Dims}

/-- Appending one adjacent write to a prefix. The tail is unchanged. -/
theorem append_write {α : Type*} (old full block : ℕ → α) (p n : ℕ)
    (h : ∀ r < n, block r = full (p + r)) :
    upd (upd old 0 p full) p n block = upd old 0 (p + n) full := by
  funext q
  by_cases hq : q < p
  · rw [upd_lt hq]
    simp [upd, hq, show q < p + n by omega]
  by_cases he : q < p + n
  · have hp : p ≤ q := by omega
    simp [upd, hp, he, h _ (show q - p < n by omega), Nat.add_sub_of_le hp]
  rw [upd_ge (le_of_not_gt he), upd_ge (by omega), upd_ge (by omega)]

theorem row_eq (u x : ℕ → Rg D) (j r : ℕ) (hr : r < C2 D) :
    scaleGF D (fun _ => u j) x r = scaleGF D u x (j * C2 D + r) := by
  have hp : 0 < 2 * D.K := by have := D.K_pos; omega
  have hm : (j * C2 D + r) % D.K = r % D.K := by
    rw [show j * C2 D + r = r + D.K * (j * 2) by unfold C2; ring, Nat.add_mul_mod_self_left]
  unfold scaleGF
  rw [hm, show j * C2 D + r = r + 2 * D.K * j by unfold C2; ring,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add, Nat.add_mul_mod_self_left]

theorem volume (D : Dims) : G4 D * C2 D = CD D := by unfold G4 C2 CD; ring

end AdvancedCryptography.ExpLUT.Arch.EncRun.ScaleRows
