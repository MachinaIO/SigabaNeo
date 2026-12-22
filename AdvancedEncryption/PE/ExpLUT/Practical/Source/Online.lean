import PE.ExpLUT.Practical.Source.Energy

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {I : Input p} {P : Profile p} {A : Data p} {d : ℕ} {e s γ K L : ℝ}

theorem row_limit (c : Scalars P s γ K L) (h : LDL.SpectralBound (liftData A) s)
    (i : Fin p.mBar) :
    (∑ k, |entry P A i k|)^2 ≤ p.mBar * (base P + K) ∧
    (∑ k, |(A k i:ℝ)|)^2 ≤ p.tau * s^2 := by
  let x : Top p := Pi.single i 1
  have hx : x ⬝ᵥ x = 1 := by simp [x,dotProduct_single]
  have ht := (abs_le.mp (top_error c h x)).2
  rw [hx] at ht
  have he : ∑ k, |entry P A i k|^2 ≤ base P + K := by
    have hm : upperPart P A x ⬝ᵥ upperPart P A x ≤ base P + K := by
      linarith [mul_nonneg c.coeff (dot_nonneg (response A x))]
    simpa [dotProduct,upperPart,x,Pi.single_apply,mul_ite,sq_abs,← sq] using hm
  have hb : ∑ k, |(A k i:ℝ)|^2 ≤ s^2 := by
    have hz := response_bound h x
    rw [hx] at hz
    simpa [response,x,Pi.single_apply,mul_ite] using hz
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
      (fun k => |entry P A i k|)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
      (fun k => |(A k i:ℝ)|)

structure Caps (P : Profile p) (s K R H M : ℝ) : Prop where
  rp : 0 ≤ R
  hp : 0 ≤ H
  row : p.mBar * (base P + K) ≤ R^2
  trap : p.tau * s^2 ≤ H^2
  low : 2*LDL.ulp (bits P) + whiteLoss P * |bottomRoot P| ≤ M
  high : 2*LDL.ulp (bits P) +
    (p.tau * (4*LDL.ulp (bits P)) + H * whiteLoss P) * |SpectralSampler.cross P| +
    (p.mBar * (4*LDL.ulp (bits P)) + R * whiteLoss P) ≤ M

variable {R H M : ℝ}

theorem cap (ha : Allowed I.T s) (ht : Table P d e)
    (c : Scalars P s γ K L) (r : Caps P s K R H M)
    (a : SpectralSampler.Row p) (j : Fin p.n) : blockLoss I P a j ≤ M := by
  obtain ⟨A,hf,h⟩ := ha
  cases a with
  | inr k => simpa only [blockLoss,Complex.norm_real,Real.norm_eq_abs] using r.low
  | inl i =>
    obtain ⟨hr,hs⟩ := row_limit c h i
    have hx := le_of_sq_le_sq (hr.trans r.row) r.rp
    have hy := le_of_sq_le_sq (hs.trans r.trap) r.hp
    have hn : 0 ≤ whiteLoss P := by unfold whiteLoss LDL.ulp; positivity
    simp only [blockLoss, mulLoss, coeff_eq hf ht, actual hf ht, liftData,
      ← Complex.ofReal_intCast,Complex.norm_real, Real.norm_eq_abs, Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul]
    refine le_trans ?_ r.high
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy hn)) (abs_nonneg _)))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx hn))

theorem online {u : Accuracy} (ha : Allowed I.T s) (ht : Table P d e)
    (c : Scalars P s γ K L) (r : Caps P s K R H M)
    (hm : ((p.mB*p.n:ℕ):ℝ) * (5*LDL.ulp (bits P) + 1.001*M)^2 ≤ 2*u.c^2) :
    ∑ i, (componentLoss I P i)^2 ≤ 2*u.c^2 := by
  have hn : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  have hr (j i) : ‖P.roots j i‖ ≤ 1.001 := by
    refine (norm_le_norm_sub_add _ (idealRoots p d j i)).trans ?_
    have hu : ‖idealRoots p d j i‖ = 1 := by simp [idealRoots,norm_pow,unit_root]
    linarith [ht.near j i,ht.small]
  have hl (a j) : 0 ≤ blockLoss I P a j := by
    cases a <;> simp only [blockLoss,mulLoss,whiteLoss,LDL.ulp] <;> positivity
  have he (i : Coordinate p) : componentLoss I P i ≤ 5*LDL.ulp (bits P) + 1.001*M := by
    have hx := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      add_le_add (le_refl (4*LDL.ulp (bits P)))
        (mul_le_mul (hr j i.2) (cap ha ht c r i.1 j) (hl _ _) (by norm_num))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hx
    unfold componentLoss
    refine (add_le_add le_rfl (div_le_div_of_nonneg_right hx hn.le)).trans ?_
    rw [mul_div_cancel_left₀ _ hn.ne']
    linarith
  have hp (i : Coordinate p) : 0 ≤ componentLoss I P i := by
    unfold componentLoss LDL.ulp
    exact add_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun _ _ =>
      add_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (hl _ _))) hn.le)
  refine le_trans (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hp i) (he i) 2) ?_
  simpa [Coordinate, Params.mB] using hm

end
end AdvancedEncryption.ExpLUT.Practical.Source
