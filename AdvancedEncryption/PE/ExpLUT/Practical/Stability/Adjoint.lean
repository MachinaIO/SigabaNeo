import PE.ExpLUT.Practical.Stability.Source

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Factor the transpose through the real inverse, the adjoint block and
the forward table, so that the only factor covariance needed is LDL.gram. -/
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}

open scoped ComplexConjugate
variable (I : Input p) (P : Profile p)

def pull (y : Coordinate p → ℝ) (a : SpectralSampler.Row p) (j : Fin p.n) :=
  ∑ k, P.roots j k * ((y (a,k) / p.n : ℝ) : ℂ)

def pairSum (u w : Spectrum p) :=
  ∑ j, ∑ a, (conj (u a j) * w a j).re

theorem inverse_dot (y : Coordinate p → ℝ) (w : Spectrum p) :
    y ⬝ᵥ inverse P w = pairSum (pull P y) w := by
  rw [dotProduct, Fintype.sum_prod_type, pairSum, Finset.sum_comm (f := fun j a =>
    (conj (pull P y a j) * w a j).re)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [inverse, LinearMap.coe_mk, AddHom.coe_mk, pull, map_sum, Finset.sum_mul,
    Complex.re_sum, Finset.sum_div, Finset.mul_sum, map_mul, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

def left (u : Spectrum p) (j : Fin p.n) (a : Fin p.mBar) := u (.inl a) j

def top (u : Spectrum p) (j : Fin p.n) (k : Fin p.mBar) :=
  ∑ a, conj (coeff I P j a k) * left u j a

def bot (u : Spectrum p) (j : Fin p.n) (k : Fin p.tau) :=
  (bottomRoot P : ℂ) * u (.inr k) j + (SpectralSampler.cross P : ℂ) *
    ∑ a, conj (block I P j k a) * left u j a

def back (u : Spectrum p) : Spectrum p :=
  Sum.elim (fun k j => top I P u j k) (fun k j => bot I P u j k)

theorem blocks_dot (u w : Spectrum p) :
    pairSum u (blocks I P w) = pairSum (back I P u) w := by
  unfold pairSum
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [blocks, LinearMap.coe_mk, AddHom.coe_mk, back, Sum.elim_inl, Sum.elim_inr,
    top, left, bot, map_add, map_mul, map_sum, starRingEnd_self_apply, Complex.conj_ofReal,
    add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, Complex.add_re, Complex.re_sum,
    Finset.sum_add_distrib]
  conv => lhs; rw [add_comm (∑ _ : Fin p.mBar, _), add_assoc]; rhs; rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    ring
  · congr 1
    · exact Finset.sum_congr rfl fun k _ => by congr 1; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      ring

def whiteAdj (u : Spectrum p) (k : Seed p) :=
  pairSum u (forward P (Pi.single k 1))

theorem transpose_eq (y : Coordinate p → ℝ) :
    (matrix I P)ᵀ *ᵥ y = whiteAdj P (back I P (pull P y)) := by
  funext k
  have e := inverse_dot P y (blocks I P (forward P (Pi.single k 1)))
  rw [blocks_dot] at e
  rw [whiteAdj, ← e]
  change ((matrix I P)ᵀ *ᵥ y) k = y ⬝ᵥ model I P (Pi.single k 1)
  rw [← matrix_apply, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one]

theorem top_energy (u : Spectrum p) (j : Fin p.n) :
    LDL.energy (top I P u j) =
      LDL.form (LDL.gram (bits P) (offline I P j)) (left u j) := by
  unfold LDL.form LDL.gram
  change _ = (∑ a, ∑ b, conj (left u j a) * (∑ k, coeff I P j a k * conj (coeff I P j b k)) * left u j b).re
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [show (∑ a, ∑ b, ∑ k, conj (left u j a) *
      (coeff I P j a k * conj (coeff I P j b k)) * left u j b) =
      ∑ k, ∑ a, ∑ b, conj (left u j a) *
      (coeff I P j a k * conj (coeff I P j b k)) * left u j b by
        rw [Finset.sum_comm (f := fun k a => ∑ b, conj (left u j a) *
          (coeff I P j a k * conj (coeff I P j b k)) * left u j b)]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  unfold top
  rw [map_sum, mul_comm, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum, map_mul, starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end AdvancedEncryption.ExpLUT.Practical.Stability
