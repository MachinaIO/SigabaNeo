import PE.ExpLUT.Practical.FastTransform.System

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

theorem slot_rms (a : Plan p 14 (147/10^15)) (T : Trap p) (k : Fin p.tau) (i : Fin p.mBar) :
    (∑ j, ‖slots 14 T j k i - rot * exactBlock T 14 j k i‖^2) ≤
      1.001*(phaseError^2 * (p.n*(trapRow T i k ⬝ᵥ trapRow T i k))) +
        1001*(p.n * forwardLoss 14 ^ 2) := by
  let x := trapRow T i k
  let w := embedding 14 x
  let u := ft (p := p) (F p 14) x
  let v := rot • ft (p := p) (idealRoots p 14) x
  have h₁ : energy (u-v) ≤ phaseError^2 * (p.n*(x ⬝ᵥ x)) := by
    have h := aligned_forward a (fun i => (x i:ℂ))
    have hh : energy (fun i => (x i:ℂ)) = x ⬝ᵥ x := by
      simp only [energy,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      simp only [dotProduct,sq]
    rw [hh] at h
    simpa only [energy,action,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,
      Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,u,v,ft] using h
  have h₂ : energy (w-u) ≤ p.n * forwardLoss 14 ^ 2 := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (embed_round a x j) 2).trans ?_
    simp
  have h := en_split (u-v) (w-u) 0.001 (by norm_num)
  rw [show u-v+(w-u)=w-v by abel] at h
  norm_num at h
  change energy (w-v) ≤ 1.001*(phaseError^2 * (p.n*(x ⬝ᵥ x))) + _
  linarith only [h,h₁,h₂]

theorem trap_rms (a : Plan p 14 (147/10^15)) (T : Trap p) (hm : p.mBar = 265)
    (hk : p.tau = 30) (hu : rawEnergy T ≤ 116000^2) :
    (∑ j, ∑ k, energy (slots 14 T j k - rot • exactBlock T 14 j k)) ≤ 793/10^12 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ => slot_rms a T k i
  rw [Finset.sum_comm]
  simp only [energy,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  conv_lhs => arg 2;ext k;rw [Finset.sum_comm]
  apply h.trans
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold rawEnergy at hu
  have hn : p.n = 32768 := a.length
  rw [show (p.n:ℝ) = 32768 by exact_mod_cast hn,show (p.mBar:ℝ) = 265 by exact_mod_cast hm,
    show (p.tau:ℝ) = 30 by exact_mod_cast hk]
  norm_num [phaseError,forwardLoss,loss,LDL.ulp]
  linarith only [hu]

def residualSum (T : Trap p) (z : Coordinate p → ℝ) :=
  ∑ j, energy (systemError T 14 z j)

theorem system_bound {V : Coordinate p → Coordinate p → ℝ} (v : Ortho V)
    (a : Plan p 14 (147/10^15)) (hm : p.mBar = 265) (hk : p.tau = 30)
    (hu : rawEnergy I.T ≤ 116000^2) (r : Cert 14 I 21000.001) :
    ∑ i, residualSum I.T (V i) ≤ 1031/10^7 := by
  have hn : p.n = 32768 := a.length
  have hs := inverse_spectral (t := 255/10^14) a (by decide) (by norm_num) (by norm_num [dev])
  let b := 2*(21000.001:ℝ)^2*(phaseError^2*p.n)+((255/10^14:ℝ)^2*p.n)
  have he (j : Fin p.n) : energy (idealRoots p 14 j) = p.n := by
    simp [energy,ordinal a.size,freq,norm_pow,unit_root]
  have hh (j k) : (∑ i, ‖systemError I.T 14 (V i) j k‖^2) ≤
      2*energy (slots 14 I.T j k - rot • exactBlock I.T 14 j k)*p.n + b := by
    refine (system_row v I.T 14 j k).trans ?_
    rw [he,add_assoc]
    apply add_le_add le_rfl
    have hl := spectral_row_error (aligned_inverse a) j
    exact add_le_add (mul_le_mul
      (mul_le_mul_of_nonneg_left (spectral_row (r.spectrum j) k) (by norm_num))
      hl (en_pos _) (by norm_num)) (spectral_row_error hs j)
  unfold residualSum
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun j =>
    2*(∑ k, energy (slots 14 I.T j k - rot • exactBlock I.T 14 j k))*p.n + p.tau*b)
    fun j _ => ?_).trans ?_
  · unfold energy
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (s := Finset.univ) fun k _ => hh j k).trans
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
    simp [energy]
  · rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (trap_rms a I.T hm hk hu) (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _)) le_rfl).trans ?_
    norm_num [b,hk,hn,phaseError]

theorem diff_sq {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    (energy x - energy y)^2 ≤ (2*energy x + 2*energy y)*energy (x-y) := by
  let a i := ‖x i‖ + ‖y i‖
  let b i := ‖x i‖ - ‖y i‖
  have h : energy x - energy y = ∑ i, a i * b i := by
    rw [energy,energy,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold a b;ring
  rw [h]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ a b).trans (mul_le_mul ?_ ?_
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by have := en_pos x;have := en_pos y;positivity))
  · unfold energy
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by unfold a;linarith only [sq_nonneg (‖x i‖ - ‖y i‖)]
  · exact Finset.sum_le_sum fun i _ => by
      rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

def zEnergy (T : Trap p) (z : Coordinate p → ℝ) :=
  ∑ j, energy (stacked (slots 14 T j) (ftRows (S p 14) z) j)

def zIdeal (T : Trap p) (z : Coordinate p → ℝ) :=
  ∑ j, energy (stacked (exactBlock T 14 j) (ftRows (idealRoots p 14) z) j)

theorem z_diff (T : Trap p) (z : Coordinate p → ℝ) :
    (zEnergy T z - zIdeal T z)^2 ≤
      (2*zEnergy T z + 2*zIdeal T z)*residualSum T z := by
  let x := fun i : Fin p.n × Fin p.tau =>
    stacked (slots 14 T i.1) (ftRows (S p 14) z) i.1 i.2
  let y := fun i : Fin p.n × Fin p.tau =>
    stacked (exactBlock T 14 i.1) (ftRows (idealRoots p 14) z) i.1 i.2
  simpa only [energy,Fintype.sum_prod_type,x,y,Pi.sub_apply,zEnergy,zIdeal,residualSum,
    systemError] using diff_sq x y

theorem rows_radial (a : Plan p 14 (147/10^15)) (z : Coordinate p → ℝ) :
    |es (ftRows (S p 14) z)-p.n*(z ⬝ᵥ z)| ≤ radialError*(p.n*(z ⬝ᵥ z)) := by
  have h := (inverse_radial a).dual (by rw [a.size];positivity)
  rw [show Source.dual (Source.dual (S p 14)) = S p 14 by funext i j;simp [Source.dual]] at h
  rw [dotProduct,Fintype.sum_prod_type,es,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hh := h (fun j => (z (i,j):ℂ))
  simp only [energy,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  simpa only [ftRows,ft,energy,action,sq] using hh

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
