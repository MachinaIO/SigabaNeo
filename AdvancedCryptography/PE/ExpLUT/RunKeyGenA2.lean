import PE.ExpLUT.RunKeyGenA1
import PE.ExpLUT.RunDecAlg

/-!
# Part A of `keyGen`: the values of the nodes

The functions the Components of `keyMidA` produce on matrices in buffers are matrices again:
`G⁻¹(A)` (`gvF`), the products `A G⁻¹(·)` of `mulPK`, `autPK` and `smulPK`, the scaled gadget
`α G`, and the table coefficients.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

variable {D : Dims}

/-! ### Indices -/

theorem ci_div (x : Col D.K) : ci x / D.K = x.1 := by
  unfold ci
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ D.K_pos, Nat.div_eq_of_lt x.2.isLt, Nat.zero_add]

theorem ci_mod (x : Col D.K) : ci x % D.K = x.2 := by
  unfold ci
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2.isLt]

theorem blk_div (u : ℕ) (x : Col D.K) : (u * (2 * D.K) + ci x) / (2 * D.K) = u := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := D.K_pos; omega),
    Nat.div_eq_of_lt (ci_lt x), Nat.zero_add]

theorem blk_mod (u : ℕ) (x : Col D.K) : (u * (2 * D.K) + ci x) % (2 * D.K) = ci x := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ci_lt x)]

theorem blk_modK (u : ℕ) (x : Col D.K) : (u * (2 * D.K) + ci x) % D.K = x.2 := by
  rw [show u * (2 * D.K) + ci x = ci x + (2 * u) * D.K by ring, Nat.add_mul_mod_self_right, ci_mod]

/-- Every index below `2K` is a gadget column. -/
theorem exists_col {q : ℕ} (hq : q < 2 * D.K) : ∃ x : Col D.K, q = ci x := by
  have hK := D.K_pos
  refine ⟨(⟨q / D.K, (Nat.div_lt_iff_lt_mul hK).mpr (by omega)⟩, ⟨q % D.K, Nat.mod_lt _ hK⟩), ?_⟩
  simp only [ci]
  exact (Nat.div_add_mod' q D.K).symm

/-- Every index below `4K` is an entry of a `2 × 2K` matrix. -/
theorem exists_entry {q : ℕ} (hq : q < 4 * D.K) : ∃ (a : Fin 2) (x : Col D.K), q = a * (2 * D.K) + ci x := by
  have hK := D.K_pos
  obtain ⟨x, hx⟩ := exists_col (D := D) (q := q % (2 * D.K)) (Nat.mod_lt _ (by omega))
  refine ⟨⟨q / (2 * D.K), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩, x, ?_⟩
  simp only
  rw [← hx]
  exact (Nat.div_add_mod' q (2 * D.K)).symm

theorem sum_cols2 {M : Type*} [AddCommMonoid M] (h : ℕ → M) :
    ∑ c ∈ Finset.range (4 * D.K * D.K), h c =
      ∑ x : Col D.K, ∑ y : Col D.K, h (ci x * (2 * D.K) + ci y) := by
  rw [show 4 * D.K * D.K = 2 * D.K * (2 * D.K) by ring, sum_range_mul, sum_range_cols]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_range_cols]

/-! ### `G⁻¹` -/

/-- `GInvT` of a matrix in a buffer. -/
noncomputable def gvF (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (q : ℕ) : Rg D :=
  binaryDigit (matF D A (q % (2 * D.K) / D.K * (2 * D.K) + q / (2 * D.K))) (q % D.K)

theorem gvF_idx (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (x y : Col D.K) :
    gvF A (ci x * (2 * D.K) + ci y) = (setting D).ginv A y x := by
  unfold gvF
  rw [blk_mod, blk_div, blk_modK, ci_div]
  rw [show ((y.1 : ℕ) * (2 * D.K) + ci x) = (y.1 : ℕ) * (2 * D.K) + ci x from rfl, matF_idx]
  exact (ginv_eq_binaryDigit D A y.1 y.2 x).symm

/-! ### Products -/

/-- **`mulPK`**: the product `MatMulT⟨4K, 4K², 1⟩` of a digit tensor and `G⁻¹(A)`. -/
theorem mulPK_sum (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (a : Fin 2) (j : Col D.K) :
    ∑ c ∈ Finset.range (4 * D.K * D.K),
        adF Ad ((a * (2 * D.K) + ci j) * (4 * D.K * D.K) + c) * gvF A c =
      mulPK (setting D) A Ad a j := by
  rw [sum_cols2]
  simp only [mulPK, Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [gvF_idx, show (↑a * (2 * D.K) + ci j) * (4 * D.K * D.K) + (ci x * (2 * D.K) + ci y) =
    ((↑a * (2 * D.K) + ci j) * (2 * D.K) + ci x) * (2 * D.K) + ci y by ring, adF_idx]

/-- **`H G⁻¹(M)`**: the product `MatMulT⟨2, 2K, 2K⟩` of a matrix and `G⁻¹(M)`. -/
theorem mulG_sum (Hm M : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (f : ℕ → Rg D)
    (hf : ∀ q < 4 * D.K, f q = matF D Hm q) (a : Fin 2) (x : Col D.K) :
    ∑ c ∈ Finset.range (2 * D.K),
        f ((a * (2 * D.K) + ci x) / (2 * D.K) * (2 * D.K) + c) *
          gvF M ((a * (2 * D.K) + ci x) % (2 * D.K) * (2 * D.K) + c) =
      (Hm * (setting D).ginv M) a x := by
  rw [blk_div, blk_mod, sum_range_cols]
  refine (Finset.sum_congr rfl fun y _ => ?_).trans (Matrix.mul_apply (M := Hm)).symm
  have := a.isLt; have := ci_lt y
  rw [hf _ (by interval_cases (a : ℕ) <;> omega), matF_idx, gvF_idx]

/-! ### The scaled gadget -/

/-- The first unit vector `(1, 0)`. -/
noncomputable def e10F : ℕ → Rg D := fun r => if r = 0 then 1 else 0

/-- The second unit vector `(0, 1)`. -/
noncomputable def e01F : ℕ → Rg D := fun r => if r = 1 then 1 else 0

/-- The scaled gadget row `r`, as `ScaleG⟨1⟩` gives it. -/
noncomputable def sgF (α : Rg D) (e : ℕ → Rg D) (q : ℕ) : Rg D :=
  (fun _ : ℕ => α) (q / (2 * D.K)) * e (q % (2 * D.K) / D.K) * gad D.N D.K (q % D.K)

theorem sgF_idx (α : Rg D) (e : ℕ → Rg D) (x : Col D.K) :
    sgF α e (ci x) = α * e x.1 * gad D.N D.K x.2 := by
  unfold sgF
  rw [Nat.mod_eq_of_lt (ci_lt x), ci_div, ci_mod]

/-- **`α G`**, from the two rows. -/
theorem smulG_entry (α : Rg D) (a : Fin 2) (x : Col D.K) :
    patch (patch (fun _ => 0) 0 (2 * D.K) (sgF α e10F)) (2 * D.K) (2 * D.K) (sgF α e01F)
        (a * (2 * D.K) + ci x) = matF D (α • (setting D).G) (a * (2 * D.K) + ci x) := by
  rw [matF_idx]
  refine Eq.trans ?_ (Matrix.smul_apply (A := (setting D).G) α a x).symm
  rw [smul_eq_mul, G_eq]
  have hx := ci_lt x
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with h | h <;> subst h
  · rw [patch_out _ _ (Or.inl (by simp; omega)), patch_in _ _ (by simp) (by simp; omega)]
    simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, sgF_idx, e10F]
    rcases Fin.exists_fin_two.mp ⟨x.1, rfl⟩ with h | h <;> simp [h]
  · rw [patch_in _ _ (by simp) (by simp; omega)]
    simp only [Fin.val_one, Nat.one_mul, Nat.add_sub_cancel_left, sgF_idx, e01F]
    rcases Fin.exists_fin_two.mp ⟨x.1, rfl⟩ with h | h <;> simp [h]

/-- **The first row of the gadget** from `ScaleG⟨1⟩(1, e₁₀)`. -/
theorem g0_entry {q : ℕ} (hq : q < 2 * D.K) : sgF (1 : Rg D) e10F q = g0F D q := by
  obtain ⟨x, rfl⟩ := exists_col (D := D) hq
  rw [sgF_idx, g0F, ci]
  rcases Fin.exists_fin_two.mp ⟨x.1, rfl⟩ with h | h <;> simp [h, e10F, x.2.isLt]

/-! ### Automorphisms and coefficients -/

theorem sigmaE_kf (t : ℕ) (x : Rg D) :
    sigmaE D.N D.K (2 ^ D.b) (expOf (2 ^ D.b) (2 ^ t) 0) x =
      (setting D).E.σ ((setting D).kf t) x := by
  rw [sigma_kf]; rfl

end AdvancedCryptography.ExpLUT.Arch.KGA
