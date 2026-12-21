import PE.ExpLUT.Practical.FastWords.Result
import PE.ExpLUT.Practical.FastWords.Totals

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

theorem floor_width {z : ℚ} (hz : 0 < z) : rawQ z = (⌊(z:ℝ)*unit⌋₊:ℤ) := by
  have hu := read_q z
  rw [quantize,trunc,ite_eq_left (by positivity)] at hu
  rw [decode_inj hu,Int.natCast_floor_eq_floor (by positivity)]
  norm_num [unit]

theorem rounding_range (h : Surrogate P) :
    R ≤ ⌊(P.roundingStd:ℝ)*unit⌋₊ ∧ ⌊(P.roundingStd:ℝ)*unit⌋₊ < 2^54*R := by
  rw [h.rounding]
  constructor
  · apply Nat.le_floor
    norm_num [R,FixedPoint.Limbs.radix,trapdoorStdDev,unit]
  · apply (Nat.floor_le_of_le (show (trapdoorStdDev:ℝ)*unit ≤ ((5*R:ℕ):ℝ) by
      norm_num [R,FixedPoint.Limbs.radix,trapdoorStdDev,unit])).trans_lt
    decide

theorem rounding_table (c : Config d I P w) (x : Seeds P) (i : Coordinate p)
    (h : Initialized P factors) :
    SafeTable (output d w I.T P x i).re (loadQ w.rounding)
      (roundParams P factors (rawCenters d I P x i)) := by
  obtain ⟨hl,hu⟩ := rounding_range c.surrogate
  have g := load_good c.words.2.1
  rw [floor_width P.roundingPos] at g
  exact ⟨center_good c x i,g,hl,hu,center_limit c x i,h.rounding _⟩

theorem white_table (h : Initialized P factors) :
    SafeTable q0 (Q.int (2^48)) (seedParams factors) := by
  refine ⟨?_,?_,by decide,by decide,by decide,h.seed⟩
  · simpa only [q0,seedParams,zero_mul] using int_good (a := 0) (by decide)
  · have e := raw_pos (n := 2^48) (by decide)
    rw [Nat.cast_pow,Nat.cast_ofNat] at e
    exact e

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
