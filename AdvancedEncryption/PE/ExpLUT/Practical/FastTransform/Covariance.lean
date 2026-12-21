import PE.ExpLUT.Practical.FastTransform.Pairing

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

variable {s γ K L U e t h g b δ : ℝ}
theorem general_residualQ {N : ℕ} {u : Accuracy}
    (ht : Table (pf P d) d e) (hs : RowError (pf P d) d t) (hi : RowError (ps P d) d t) (hp : 0 < t)
    (r : Cert d I s) (hr : Near d I h)
    (c : Scalars P s γ K L) (hc : Compare P s K L h g b δ)
    (hb : totalCost P s K L b h δ t ≤ (N:ℝ)^2*u.d) :
    Residual u I P (linearMapQ d I P) N := by
  intro z
  let x := slotAdj d I P (ftRows (S p d) z)
  let y := slotAdj d I P (ftRows (idealRoots p d) z)
  let Y := p.n * (z ⬝ᵥ z)
  let V := quad (BoxGaussian.shape I.T (pre P) (variance P.gadgetStd)) z
  have hy : es y ≤ b*Y := (back_boundQ c r hc.full _).trans (le_of_eq (by rw [exact_rows ht.size]))
  have hxy : es (x-y) ≤ t^2*(b*Y) := by
    unfold x y
    rw [← back_subQ]
    refine (back_boundQ c r hc.full _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (rows_error hi z) hc.bp
  have ha : es (y-Source.flip y) ≤ flipCost P b h δ * Y :=
    (pairedQ ht.size r hr c hc (exact_flip ht.size z)).trans (le_of_eq (by rw [exact_rows ht.size]))
  have hf := frame_bound ht hs hp hy hxy ha
  rw [frame_convert, show frameCost (pf P d) b h δ t = frameCost P b h δ t from rfl] at hf
  have hv : |es y - p.n*V| ≤ modelCost P s K L h * Y :=
    ideal_backQ ht.size c r hr hc.sp hc.hp z
  have hm : |es x - p.n*V| ≤ ((2*t+t^2)*b + modelCost P s K L h)*Y := by
    refine (abs_sub_le _ _ _).trans ((add_le_add (es_change hp hy hxy) hv).trans ?_)
    exact le_of_eq (by ring)
  have hn : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  apply (mul_le_mul_iff_right₀ (pow_pos hn 2)).mp
  rw [scaled_diffQ]
  change |whiteAdj (pf P d) x ⬝ᵥ whiteAdj (pf P d) x - p.n*(p.n*V)| ≤ _
  refine (abs_sub_le _ _ _).trans ((add_le_add hf ?_).trans
    (show _ + p.n*(((2*t+t^2)*b + modelCost P s K L h)*Y) ≤ _ from ?_))
  · rw [← mul_sub,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hm hn.le
  · have hi := mul_le_mul_of_nonneg_right hb
      (mul_nonneg (sq_nonneg (p.n:ℝ)) (dot_nonneg z))
    unfold totalCost at hi
    unfold Y
    linarith

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
