import SigabaNeoStd.Encode.ListBlocks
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

open SigabaNeo.Encode
open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

variable {D : Dims}

/-! ### Indices -/

/-- Every index below `4K` is an entry of a `2 × 2K` matrix. -/
theorem exists_entry {q : ℕ} (hq : q < 4 * D.K) : ∃ (a : Fin 2) (x : Col D.K), q = a * (2 * D.K) + colIdx x := by
  have hK := D.K_pos
  obtain ⟨x, hx⟩ := exists_colIdx D (c := q % (2 * D.K)) (Nat.mod_lt _ (by omega))
  refine ⟨⟨q / (2 * D.K), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩, x, ?_⟩
  simp only
  rw [hx]
  exact (Nat.div_add_mod' q (2 * D.K)).symm

theorem sum_cols2 {M : Type*} [AddCommMonoid M] (h : ℕ → M) :
    ∑ c ∈ Finset.range (4 * D.K * D.K), h c =
      ∑ x : Col D.K, ∑ y : Col D.K, h (colIdx x * (2 * D.K) + colIdx y) := by
  rw [show 4 * D.K * D.K = 2 * D.K * (2 * D.K) by ring, sum_range_mul, sum_range_cols]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_range_cols]

/-! ### `G⁻¹` -/

/-- `GInvT` of a matrix in a buffer. -/
noncomputable def gvF (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (q : ℕ) : Rg D :=
  binaryDigit (matF D A (q % (2 * D.K) / D.K * (2 * D.K) + q / (2 * D.K))) (q % D.K)

theorem gvF_idx (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (x y : Col D.K) :
    gvF A (colIdx x * (2 * D.K) + colIdx y) = (setting D).ginv A y x := by
  unfold gvF
  rw [colOffset_mod, colOffset_div, colOffset_modK, colIdx_div]
  rw [show ((y.1 : ℕ) * (2 * D.K) + colIdx x) = (y.1 : ℕ) * (2 * D.K) + colIdx x from rfl, matF_idx]
  exact (ginv_eq_binaryDigit D A y.1 y.2 x).symm

/-! ### Products -/

/-- **`mulPK`**: the product `MatMulT⟨4K, 4K², 1⟩` of a digit tensor and `G⁻¹(A)`. -/
theorem mulPK_sum (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (a : Fin 2) (j : Col D.K) :
    ∑ c ∈ Finset.range (4 * D.K * D.K),
        adF Ad ((a * (2 * D.K) + colIdx j) * (4 * D.K * D.K) + c) * gvF A c =
      mulPK (setting D) A Ad a j := by
  rw [sum_cols2]
  simp only [mulPK, Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [gvF_idx, show (↑a * (2 * D.K) + colIdx j) * (4 * D.K * D.K) + (colIdx x * (2 * D.K) + colIdx y) =
    ((↑a * (2 * D.K) + colIdx j) * (2 * D.K) + colIdx x) * (2 * D.K) + colIdx y by ring, adF_idx]

/-- **`H G⁻¹(M)`**: the product `MatMulT⟨2, 2K, 2K⟩` of a matrix and `G⁻¹(M)`. -/
theorem mulG_sum (Hm M : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (f : ℕ → Rg D)
    (hf : ∀ q < 4 * D.K, f q = matF D Hm q) (a : Fin 2) (x : Col D.K) :
    ∑ c ∈ Finset.range (2 * D.K),
        f ((a * (2 * D.K) + colIdx x) / (2 * D.K) * (2 * D.K) + c) *
          gvF M ((a * (2 * D.K) + colIdx x) % (2 * D.K) * (2 * D.K) + c) =
      (Hm * (setting D).ginv M) a x := by
  rw [colOffset_div, colOffset_mod, sum_range_cols]
  refine (Finset.sum_congr rfl fun y _ => ?_).trans (Matrix.mul_apply (M := Hm)).symm
  have := a.isLt; have := colIdx_lt y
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
    sgF α e (colIdx x) = α * e x.1 * gad D.N D.K x.2 := by
  unfold sgF
  rw [Nat.mod_eq_of_lt (colIdx_lt x), colIdx_div, colIdx_mod]

/-- **`α G`**, from the two rows. -/
theorem smulG_entry (α : Rg D) (a : Fin 2) (x : Col D.K) :
    upd (upd (fun _ => 0) 0 (2 * D.K) (sgF α e10F)) (2 * D.K) (2 * D.K) (sgF α e01F)
        (a * (2 * D.K) + colIdx x) = matF D (α • (setting D).G) (a * (2 * D.K) + colIdx x) := by
  rw [matF_idx]
  refine Eq.trans ?_ (Matrix.smul_apply (A := (setting D).G) α a x).symm
  rw [smul_eq_mul, G_eq]
  have hx := colIdx_lt x
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with h | h <;> subst h
  · rw [upd_out _ _ (Or.inl (by simp; omega)), upd_at (by simp) (by simp; omega)]
    simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, sgF_idx, e10F]
    rcases Fin.exists_fin_two.mp ⟨x.1, rfl⟩ with h | h <;> simp [h]
  · rw [upd_at (by simp) (by simp; omega)]
    simp only [Fin.val_one, Nat.one_mul, Nat.add_sub_cancel_left, sgF_idx, e01F]
    rcases Fin.exists_fin_two.mp ⟨x.1, rfl⟩ with h | h <;> simp [h]

/-- **The first row of the gadget** from `ScaleG⟨1⟩(1, e₁₀)`. -/
theorem g0_entry {q : ℕ} (hq : q < 2 * D.K) : sgF (1 : Rg D) e10F q = g0F D q := by
  obtain ⟨x, rfl⟩ := exists_colIdx D hq
  rw [sgF_idx, g0F, colIdx]
  rcases Fin.exists_fin_two.mp ⟨x.1, rfl⟩ with h | h <;> simp [h, e10F, x.2.isLt]

/-! ### Automorphisms and coefficients -/

theorem sigmaE_kf (t : ℕ) (x : Rg D) :
    sigmaE D.N D.K (2 ^ D.b) (expOf (2 ^ D.b) (2 ^ t) 0) x =
      (setting D).E.σ ((setting D).kf t) x := by
  rw [sigma_kf]; rfl

end AdvancedCryptography.ExpLUT.Arch.KGA
