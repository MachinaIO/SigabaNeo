import PE.ExpLUT.Practical.FastWords.Assembly

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

set_option maxHeartbeats 300000
variable {w : Inputs}

def mix (d : ℕ) (T : Trap p) (P : Profile p) (x : Seeds P) (j : Fin p.n) (i : Fin p.mBar) :=
  accumulate c0 (fun k => (trapScratch d T j k i).times (whiteFFT d P x (.inr k) j)) Finset.univ

def applySlot (d : ℕ) (w : Inputs) (T : Trap p) (P : Profile p) (x : Seeds P)
    (r : SpectralSampler.Row p) (j : Fin p.n) :=
  match r with
  | .inl i =>
    let v := (mix d T P x j i).scale (scales w).cross
    accumulate v (fun k => (lowerScratch d w T j i k).times (whiteFFT d P x (.inl k) j))
      (Finset.univ.filter fun k => k ≤ i)
  | .inr k => (whiteFFT d P x (.inr k) j).scale (scales w).bottom

theorem white_norm (c : Config d I P w) (x : Seeds P) (i : SpectralSampler.Row p) (j : Fin p.n) :
    ‖seedQ d P x i j‖ ≤ 800000 := (c.bound.white x i).2.2 j

theorem mix_rel (c : Config d I P w) (x : Seeds P) (j : Fin p.n) (i : Fin p.mBar) :
    Rel (mix d I.T P x j i) (trapPart d I.T (seedQ d P x) j i Finset.univ) := by
  refine sum_rel (fun k => (scratch_rel c j k i).small (white_fft c x _ j) ?_)
    (fun s => ((c.bound.apply x j).1 i s).1.trans_lt (by norm_num))
  exact (mul_le_mul (c.bound.slots_packed j k i) (white_norm c x _ j)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem apply_rel (c : Config d I P w) (x : Seeds P) (r : SpectralSampler.Row p) (j : Fin p.n) :
    Rel (applySlot d w I.T P x r j) (applyQ d I P (seedQ d P x) r j) := by
  obtain ⟨h₁,h₂,h₃⟩ := c.bound.apply x j
  cases r with
  | inl i =>
    rw [through_diagonal,applySlot,scaledPart]
    refine accumulate_rel ((mix_rel c x j i).scale c.scale.cross
      ((h₁ i _).2.trans (by norm_num))) _ ?_ (fun s => (h₂ i s).trans (by norm_num))
    intro k _
    exact (lower_scratch c j i k).small (white_fft c x _ j)
      ((mul_le_mul (c.bound.lower_packed j i k) (white_norm c x _ j)
        (norm_nonneg _) (by norm_num)).trans (by norm_num))
  | inr k =>
    rw [applySlot,applyQ]
    exact (white_fft c x _ j).scale c.scale.bottom ((h₃ k).1.trans (by norm_num))

def output (d : ℕ) (w : Inputs) (T : Trap p) (P : Profile p) (x : Seeds P) (i : Coordinate p) :=
  backward d (applySlot d w T P x i.1) i.2

theorem output_rel (c : Config d I P w) (x : Seeds P) (i : Coordinate p) :
    Rel (output d w I.T P x i) (inverseQ d (applyQ d I P (seedQ d P x) i.1) i.2) := by
  obtain ⟨_,a⟩ := c.fit
  exact backward_rel a c.hi (c.bound.finish x i.1) (apply_rel c x i.1) i.2

theorem center_good (c : Config d I P w) (x : Seeds P) (i : Coordinate p) :
    Good (output d w I.T P x i).re (rawCenters d I P x i) := by
  rw [c.certificate.centers,centersQ]
  apply Rep.good
  change Rep _ ((centerInt _ _ _ : ℝ) / 2^64)
  rw [center_decode]
  exact (output_rel c x i).re

theorem center_limit (c : Config d I P w) (x : Seeds P) (i : Coordinate p) :
    (rawCenters d I P x i).natAbs < 2^124 := by
  apply in_range (b := 60)
  rw [c.certificate.centers,centersQ,decode,center_decode,inverseQ,← Complex.ofReal_natCast]
  simp only [LDL.roundC,Complex.div_ofReal_re]
  apply (trunc_abs _).trans_lt
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (p.n:ℝ)),
    div_lt_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt i.2.isLt)]
  have hn : 16 ≤ (p.n:ℝ) := by exact_mod_cast c.lo
  have hv := ((c.bound.finish x i.1).2 i.2).2.1
  exact ((Complex.abs_re_le_norm _).trans_lt hv).trans_le (by linarith)

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
