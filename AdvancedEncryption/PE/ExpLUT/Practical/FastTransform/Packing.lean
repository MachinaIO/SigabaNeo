import PE.ExpLUT.Practical.FastTransform.RawCenters

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

/-- Sign bit in the top word, sixty-three integer bits and sixty-four fraction
bits. We store the concatenated value of the two limbs. -/
def storeWord (z : ℤ) := (if z < 0 then 2^127 else 0 : ℕ) + z.natAbs
def loadWord (z : ℕ) : ℤ :=
  if z >>> 127 = 0 then (z:ℤ) else -((z &&& (2^127-1) : ℕ):ℤ)

theorem packed_word {z : ℤ} (hz : z.natAbs < 2^127) :
    storeWord z < 2^128 ∧ loadWord (storeWord z) = z := by
  unfold storeWord loadWord
  rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : z < 0
  · rw [ite_eq_left h,Nat.add_div_left _ (by positivity),Nat.div_eq_of_lt hz,
      Nat.add_mod_left,Nat.mod_eq_of_lt hz]
    simp only [zero_add,one_ne_zero,ite_false]
    omega
  · rw [ite_eq_right h,zero_add,Nat.div_eq_of_lt hz,ite_eq_left (by rfl)]
    omega

def packedC (z : WordC) : Prop :=
  (storeWord z.re < 2^128 ∧ loadWord (storeWord z.re) = z.re) ∧
  (storeWord z.im < 2^128 ∧ loadWord (storeWord z.im) = z.im)

theorem in_range {a : ℤ} {b : ℕ} (h : |decode 64 a| < 2^b) : a.natAbs < 2^(b+64) := by
  rw [decode,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^64),div_lt_iff₀ (by positivity),
    ← pow_add,← Int.cast_abs] at h
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem packable {z : WordC} (h : ‖readC z‖ < 2^63) : packedC z := by
  exact ⟨packed_word (in_range (a := z.re) (b := 63) ((Complex.abs_re_le_norm _).trans_lt h)),
    packed_word (in_range (a := z.im) (b := 63) ((Complex.abs_im_le_norm _).trans_lt h))⟩

theorem packed_slots (a : Ranges d I P) (j : Fin p.n) (k : Fin p.tau) (i : Fin p.mBar) :
    packedC (rawTrap d I.T j k i) := by
  apply packable
  rw [read_trap]
  exact (a.slots_packed j k i).trans_lt (by norm_num)

theorem packed_lower (hf : bits P = 64) (a : Ranges d I P) (j : Fin p.n) (i k : Fin p.mBar) :
    packedC (rawLower d I P j i k) := by
  apply packable
  rw [read_lower hf a]
  exact (a.lower_packed j i k).trans_lt (by norm_num)

theorem centers_range (hf : bits P = 64) (hg : P.grid = 48) (a : Ranges d I P) (x : Seeds P)
    (i : Coordinate p) : (rawCenters d I P x i).natAbs < 2^127 := by
  apply in_range (b := 63)
  rw [read_centers hf hg a,centersQ,decode,center_decode]
  exact (Complex.abs_re_le_norm _).trans_lt ((a.finish x i.1).2 i.2).2.2

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
