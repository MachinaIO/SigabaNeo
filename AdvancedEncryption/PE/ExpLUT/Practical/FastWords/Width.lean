import PE.ExpLUT.Practical.FastWords.Geometry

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
open BlockSampler BlockSampler.IntegerTable
variable {w : Inputs}

def widthWord (w : Inputs) (e : GPV.Event p) : Q :=
  let j := e.2.2.val
  let t := loadQ w.gadget
  if j = 0 then
    (t.times (digitNorm p (p.digitsPerLimb-1)).sqrt).over (Q.int ↑(p.qPrimes.get e.1))
  else (t.times (digitNorm p (j-1)).sqrt).over (digitNorm p j).sqrt

theorem width_product (g : Geometry P) (l : Loaded w P) (hk : k < p.digitsPerLimb) :
    NatRep ((loadQ w.gadget).times (digitNorm p k).sqrt)
      (⌊(P.gadgetStd:ℝ)*unit⌋₊ * rawNorm p k / R) := by
  have hh := load_good l.2.2
  rw [floor_width P.gadgetPos] at hh
  obtain ⟨h,_,hu⟩ := raw_norm g hk
  refine NatRep.times hh h ((Nat.div_lt_iff_lt_mul (by decide)).mpr ?_)
  exact (Nat.mul_le_mul g.input hu.le).trans_lt (by decide)

theorem width_word (g : Geometry P) (l : Loaded w P) (e : GPV.Event p) :
    NatRep (widthWord w e) (gadgetSigma P e) := by
  have h := (g.widths e).2.trans (by decide : 8*R < limit)
  simp only [widthWord,gadgetSigma] at h ⊢
  split <;> rename_i hj <;> simp only [hj,ite_true,ite_false] at h
  · have ht := width_product g l (k := p.digitsPerLimb-1) (by have := g.count;omega)
    obtain ⟨hp,hq⟩ := g.primes e.1
    have hs := ht.over (raw_pos (hq.trans (by decide : 2^30 < R)))
      (Nat.mul_pos hp (by decide))
    rw [Nat.mul_div_mul_right _ _ (by decide : 0 < R)] at hs
    exact hs h
  · have ht := width_product g l (k := e.2.2.val-1) (by have := e.2.2.isLt;omega)
    have hs := raw_norm g e.2.2.isLt
    exact ht.over hs.1 hs.2.1 h

theorem small_geometry : Geometry smallProfile := by
  refine ⟨by decide,by decide,?_,?_,?_,?_,smallSigma,smallInitialized⟩
  · intro i hi
    change i < 3 at hi
    interval_cases i <;> decide
  · intro i hi
    change i < 3 at hi
    interval_cases i <;> norm_num [GPV.normSq,Finset.sum_range_succ,small]
  · have h : ∀ q ∈ small.qPrimes, 0 < q ∧ q < 2^30 := by decide +kernel
    intro i
    exact h _ (List.get_mem _ _)
  · change ⌊(((1024+1 : ℚ) * trapdoorStdDev : ℚ) : ℝ) * unit⌋₊ ≤ 2^15*R
    apply Nat.floor_le_of_le
    norm_num [unit,R,FixedPoint.Limbs.radix,trapdoorStdDev]

theorem noisy_geometry : Geometry noisyProfile := by
  refine ⟨by decide,by decide,?_,?_,?_,?_,noisySigma,noisyInitialized⟩
  · intro i hi
    change i < 3 at hi
    interval_cases i <;> decide
  · intro i hi
    change i < 3 at hi
    interval_cases i <;> norm_num [GPV.normSq,Finset.sum_range_succ,smallNoisy,small]
  · have h : ∀ q ∈ smallNoisy.qPrimes, 0 < q ∧ q < 2^30 := by decide +kernel
    intro i
    exact h _ (List.get_mem _ _)
  · change ⌊(((1024+1 : ℚ) * trapdoorStdDev : ℚ) : ℝ) * unit⌋₊ ≤ 2^15*R
    apply Nat.floor_le_of_le
    norm_num [unit,R,FixedPoint.Limbs.radix,trapdoorStdDev]

theorem calendar_geometry : Geometry calendarProfile := by
  refine ⟨by decide,by decide,?_,?_,?_,?_,calendarSigma,calendarInitialized⟩
  · intro i hi
    change i < 2 at hi
    interval_cases i <;> decide
  · intro i hi
    change i < 2 at hi
    interval_cases i <;> norm_num [GPV.normSq,Finset.sum_range_succ,calendar]
  · have h : ∀ q ∈ calendar.qPrimes, 0 < q ∧ q < 2^30 := by decide +kernel
    intro i
    exact h _ (List.get_mem _ _)
  · change ⌊(((4096+1 : ℚ) * trapdoorStdDev : ℚ) : ℝ) * unit⌋₊ ≤ 2^15*R
    apply Nat.floor_le_of_le
    norm_num [unit,R,FixedPoint.Limbs.radix,trapdoorStdDev]

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
