import PE.ExpLUT.Practical.FastTransform.Projection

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

def stackSum (T : Trap p) (d : ℕ) (w : Spectrum p) :=
  ∑ j, energy (stacked (slots d T j) w j)

theorem approx_weight (c : Scalars P s γ K L) (r : Cert d I s) (w : Spectrum p) :
    |es (slotAdj d I P w) - (pre P*es w - variance P.gadgetStd*stackSum I.T d w)| ≤
      localCost s K L * es w := by
  rw [stackSum,es_freq,es_freq,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => slice_modelQ c r w j)

theorem proj_cost (a : Plan p 14 (147/10^15))
    (r : Cert 14 I s) (hr : Near 14 I h)
    (c : Scalars P s γ K L) (hc : Compare P s K L h g b δ)
    (z : Coordinate p → ℝ) (hz : z ⬝ᵥ z = 1) :
    let x := slotAdj 14 I P (ftRows (S p 14) z)
    |whiteAdj (pf P 14) x ⬝ᵥ whiteAdj (pf P 14) x - p.n*es x| ≤
      radialCost P b h δ (255/10^14) * (p.n:ℝ)^2 := by
  intro x
  let y := slotAdj 14 I P (ftRows (idealRoots p 14) z)
  let t : ℝ := 255/10^14
  have ht := (a.tables P (by norm_num [fe])).1
  have hs : Spectral ((pf P 14).roots - idealRoots p 14) t :=
    forward_spectral a (by decide) (by norm_num) (by norm_num [t,dev])
  have hi : Spectral ((ps P 14).roots - idealRoots p 14) t :=
    inverse_spectral a (by decide) (by norm_num) (by norm_num [t,dev])
  have hy : es y ≤ b*p.n := (back_boundQ c r hc.full _).trans
    (le_of_eq (by rw [exact_rows a.size,hz,mul_one]))
  have hxy : es (x-y) ≤ t^2*(b*p.n) := by
    unfold x y
    rw [← back_subQ]
    refine (back_boundQ c r hc.full _).trans ?_
    rw [mul_left_comm]
    have he := rows_errorQ hi z
    rw [hz,mul_one] at he
    exact mul_le_mul_of_nonneg_left he hc.bp
  have ha : es (y-Source.flip y) ≤ flipCost P b h δ * p.n :=
    (pairedQ a.size r hr c hc (exact_flip a.size z)).trans
      (le_of_eq (by rw [exact_rows a.size,hz,mul_one]))
  have hf := frame_boundQR (by norm_num [t]) ht hs (forward_radial a) hy hxy ha
  rw [frame_convert,← sq] at hf
  exact hf

theorem ideal_weight (a : Plan p 14 (147/10^15))
    (r : Cert 14 I 21000.001) (hr : Near 14 I (492/10^9))
    (z : Coordinate p → ℝ) (hz : z ⬝ᵥ z = 1) :
    (zEnergy I.T z - zIdeal I.T z)^2 ≤
      (4*21002^2*p.n)*residualSum I.T z := by
  have hn : 0 ≤ (p.n:ℝ) := Nat.cast_nonneg _
  have hs := (abs_le.mp (rows_radial a z)).2
  rw [hz,mul_one] at hs
  have hx : zEnergy I.T z ≤ (21000.001+1)^2 * es (ftRows (S p 14) z) := by
    rw [es_freq,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      stack_limit (by norm_num : (0:ℝ) < 21000.001) (resp_normQ r j) _ j
  have hy : zIdeal I.T z ≤ 21002^2 * p.n := by
    suffices h : zIdeal I.T z ≤ (21001+1)^2 * es (ftRows (idealRoots p 14) z) by
      rw [exact_rows a.size,hz,mul_one] at h
      norm_num at h ⊢;exact h
    rw [es_freq,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => stack_limit (by norm_num : (0:ℝ) < 21001) ?_ _ j
    intro x
    have h₁ := resp_normQ r j x
    have h₂ := resp_changeQ r hr (by norm_num) (by norm_num) j x
    linarith only [(abs_le.mp h₂).1,h₁,en_pos x]
  refine (z_diff _ _).trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => en_pos _))
  unfold radialError at hs
  linarith only [hn,hs,hx,hy]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
