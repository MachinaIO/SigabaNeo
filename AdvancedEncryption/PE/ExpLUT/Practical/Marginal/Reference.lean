import PE.ExpLUT.Practical.Marginal.Iso
import PE.ExpLUT.Practical.Marginal.Wrap

namespace AdvancedEncryption.ExpLUT.Practical.Source.Marginal
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {ι : Type} [Fintype ι] {p : Params}

variable [NeZero p.q]

/-- The statistic adds the two selected bottom coefficients in the residue ring. -/
def statistic (k : Fin p.tau) (i j : Fin p.n) (D : ℝ) (X : Column p) :=
  probe D ((X.2 k i + X.2 k j).valMinAbs:ℝ)

omit [NeZero p.q] in
theorem statistic_lift (k : Fin p.tau) (i j : Fin p.n) (D : ℝ)
    (x : Coordinate p → ℤ) :
    statistic k i j D (projectCol x) =
      probe D (((x (.inr k,i) + x (.inr k,j) : ℤ) : ZMod p.q).valMinAbs:ℝ) := by
  rw [Int.cast_add]
  rfl

omit [NeZero p.q] in
theorem ref_quad (T : Trap p) (k : Fin p.tau) {i j : Fin p.n} (hij : i ≠ j) (b g : ℝ) :
    quad (cov (operator T) b g) (two (.inr k,i) (.inr k,j)) = 2*(b-g) := by
  have e (a : Fin p.n) : (operator T)ᵀ *ᵥ Pi.single (.inr k,a) (1:ℝ) =
      Pi.single (k,a) 1 := by
    rw [mulVec_single_one]
    funext l
    change (if (k,a) = l then (1:ℝ) else 0) = _
    simp [Pi.single_apply,eq_comm]
  rw [cov_quad,two_sq (by simp [hij])]
  unfold two
  rw [mulVec_add,e,e]
  rw [show Pi.single (k,i) (1:ℝ) + Pi.single (k,j) (1:ℝ) = two (k,i) (k,j) from rfl,
    two_sq (by simp [hij])]
  ring

def refBound : ℝ := 70710678118654729/10^17

theorem ref_lower (I : Input p) (P : Profile p) (h : Stability.Domain I P)
    (hb : 1024 ≤ variance p.sigma) (hn : p.mB*p.n ≤ 2^24)
    (k : Fin p.tau) {i j : Fin p.n} (hij : i ≠ j) {D : ℝ} (hd : 256 ≤ D)
    (ht : 2*(variance p.sigma - variance P.gadgetStd) ≤ D*(1+1/10^15)) :
    ENNReal.ofReal refBound ≤ avg (Convolution.reference P.gadgetStd I.T) (statistic k i j D) := by
  let v : Coordinate p → ℝ := two (.inr k,i) (.inr k,j)
  let Q := cov (operator I.T) (variance p.sigma) (variance P.gadgetStd)
  let T := D + quad Q v
  have hp := sigma_pos P
  have hh : Q.PosDef := margin_pos (variance_pos hp) h
  have hf : Floor Q 4 := fun y => le_trans (by
    norm_num
    exact mul_le_mul_of_nonneg_right (by linarith : 16 ≤ variance p.sigma/64) (dot_nonneg y))
      (margin_lower h y)
  have hq (l) : 0 < Q⁻¹ l l ∧ Q⁻¹ l l ≤ 1/16 := by
    have he := inverse_bound hh hf (Pi.single l 1)
    rw [unit_quad] at he
    norm_num at he
    exact ⟨hh.inv.diag_pos,by linarith⟩
  have hD : 0 < D := by linarith
  have hT : 0 < T := add_pos_of_pos_of_nonneg hD (nonneg_quad hh v)
  have hr : 7071067811865473/10^16 ≤ ratio D T := by
    apply ratio_lower hD hT
    unfold T Q v
    rw [ref_quad I.T k hij]
    linarith only [ht,hD]
  let μ := perturbLaw hp P.gadgetPos hh
  have hl (x : Coordinate p → ℤ) :
      μ x = kernel (quad Q⁻¹ (realVec x-0)) * (∑' y, weight Q y)⁻¹ := by
    rw [sub_zero]
    unfold μ perturbLaw
    rw [PMF.normalize_apply]
    rfl
  have hw : Q⁻¹ *ᵥ Q *ᵥ v = v := by
    rw [mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hh.isUnit),one_mulVec]
  have he := (gaussian (T := T) (D := D) hh.inv hl hw rfl (by linarith)
    (by simpa [Coordinate,Params.mB] using hn)
    (update_wide hq hD (fun l => two_bound _ _ l hd))).1
  simp only [dotProduct_zero,bell,ne_eq,not_false_eq_true,zero_pow,OfNat.ofNat_ne_zero,
    zero_div,neg_zero,Real.exp_zero,mul_one] at he
  rw [Convolution.reference_eq hp P.gadgetPos hh,avg_map]
  refine le_trans ?_ (avg_mono μ (f := fun x => probe D (v ⬝ᵥ realVec x)) ?_)
  · rw [ENNReal.ofReal_le_iff_le_toReal (probe_finite _ hD _)]
    unfold slack at he
    unfold refBound
    linarith only [hr,he]
  · intro x
    rw [statistic_lift]
    unfold v
    rw [two_dot]
    simpa only [Int.cast_add,realVec] using
      (cast_lower (q := p.q) (x (.inr k,i)+x (.inr k,j)) hD)

end
end AdvancedEncryption.ExpLUT.Practical.Source.Marginal
