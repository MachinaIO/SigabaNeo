import PE.ExpLUT.Practical.FastTransform.Column

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

open BlockSampler SamplerError
variable [NeZero p.q] (d : ℕ) (I : Input p) (P : Profile p)

def exactQ := PreimageSampling.run I (untruncated (fastScheme d I P)) (exactG P)

theorem canonicalQ (sur : Surrogate P) (hf : P.gadget.f = 64)
    (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e)
    (hn : p.n*p.tau ≤ 2^20) (hc : p.mB*p.n ≤ 2^24) :
    CloseTo (impl I (fastScheme d I P)) (exactQ d I P) (ENNReal.ofReal (1/2^47)) := by
  have h₁ : 1 ≤ (fastScheme d I P).width := by
    simp only [fastScheme,scheme, sur.rounding]
    linarith [Smoothing.rounding_width]
  have h₂ : (fastScheme d I P).width * Real.sqrt (fastScheme d I P).M ≤ (fastScheme d I P).roundCut := by
    have hh : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    simp only [fastScheme,scheme, sur.rounding, sur.roundPower, sur.roundRadius]
    norm_num at hh
    norm_num [trapdoorStdDev, show Real.sqrt 64 = 8 by norm_num [Real.sqrt_eq_iff_mul_self_eq]]
    linarith
  unfold impl samplePre PreimageSampling.run exactQ
  apply CloseTo.mono ((perturb_tv (fastScheme d I P) h₁ h₂).bind fun y _ =>
    (canonical_exact P sur hf hw hn (syndrome I y)).map (fun z => y + stack I.T z))
  rw [← ENNReal.ofReal_add (add_nonneg (seedError_nonneg _) (roundingError_nonneg _))
    (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have he : ((p.mB*p.n : ℕ) : ℝ) ≤ 2^24 := by exact_mod_cast hc
  change seedError (scheme I P) + roundingError (scheme I P) + _ ≤ _
  linarith [seed_bound I P sur, ConcreteTV.round_bound I P sur]


variable {N : ℕ}
theorem column_transfer {fee : ℝ} (hn' : 0 ≤ fee) (I : Input p) (P : Profile p) (sz : Sizes P N) (hd : Domain I P)
    (hc : CloseTo (untruncated (fastScheme d I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (fee)))
    (hf : P.gadget.f = 64) (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e)
    (hn : p.n*p.tau ≤ 2^20) (hs : Surrogate P) (D : Tables p) (ht : Strict.DrawBounds I P D) :
    CloseTo (columnQ d I P D).law ((ideal I P.ok).map some)
      (ENNReal.ofReal (Strict.columnCost p fee)) := by
  let R := Convolution.projected P
  have h := Gadget.density I R hw hn
  have h' := Gadget.density I P hw hn
  have hb := variance_pos (sigma_pos P)
  have hg := variance_pos P.gadgetPos
  have ha := comparison I P (by rw [← cov_eq]; exact margin_pos hb hd)
    (margin_wide hb hg sz.gadget hd) (by rw [Nat.mul_comm]; omega)
  have hm := target_mass I R h (fun x _ => (ha x).2)
  have hi := ideal_tv I (R.reference I.T) (gadgetBase (scheme I P)) (targetBase p)
    (gadget_nonempty (scheme I P)) (target_nonempty I P.ok)
    (by norm_num [ε] : 0 ≤ 3*ε)
    (K := ENNReal.ofReal (1+ε) * Gadget.uniformMass p)
    (fun v => (syndrome_mass I P h' v).2.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num [ε])) _))
    (fun x _ => compare_mass hm (ha x).1)
  have hx : CloseTo (exactQ d I P)
      (PreimageSampling.run I (R.reference I.T) (idealG (gadgetBase (scheme I P)) (gadget_nonempty (scheme I P))))
      (ENNReal.ofReal (fee) + ENNReal.ofReal (3*ε/4)) := by
    exact hc.bind fun y _ =>
      (exactG_tv I P h' (syndrome I y)).map (fun z => y + stack I.T z)
  rw [column_lawQ]
  apply ((table_tv d I P D ht).trans
    (((canonicalQ d I P hs hf hw hn sz.dim).trans (hx.trans hi)).map some)).mono
  unfold Strict.columnCost
  rw [ENNReal.ofReal_add (by positivity) (by unfold ε; positivity),
    ENNReal.ofReal_add (by norm_num) (by unfold ε; positivity),
    ENNReal.ofReal_add (by unfold ε; positivity) (by norm_num [ε]),
    ENNReal.ofReal_add hn' (by norm_num [ε])]


end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
