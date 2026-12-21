import PE.ExpLUT.Practical.FastWords.Mass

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
open FixedPoint.Limbs
open scoped Classical

def feedBit (a : Mag) (i : ℕ) :=
  let u := if 128 ≤ i then a.hi else if 64 ≤ i then a.lo else 0
  u.val >>> (i &&& 63) &&& 1

theorem feed_bit (a : Mag) (hi : k < 192) :
    feedBit a k = a.val*R / 2^k % 2 := by
  have ht : (a.val*R).testBit k =
      (if 64 ≤ k then maskBit a (k-64) else false) := by
    unfold R FixedPoint.Limbs.radix
    rw [Nat.testBit_mul_two_pow]
    split
    · rename_i h; simp [h,mask_bit a (show k-64 < 128 by omega)]
    · rename_i h; simp [h]
  have he : ((feedBit a k) == 1) = (a.val*R).testBit k := by
    rw [ht,feedBit,maskBit,show 63=2^6-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
    by_cases h : 64 ≤ k
    · rw [ite_eq_left h,ite_eq_left h]
      simp only [Nat.and_two_pow_sub_one_eq_mod,show (k-64)%2^6=k%2^6 by omega]
      by_cases h' : 128 ≤ k
      · simp [h',show ¬ k-64<64 by omega]
      · simp [h',show k-64<64 by omega]
    · simp [h,show ¬128 ≤ k by omega]
  rw [Nat.testBit_eq_decide_div_mod_eq] at he
  have hb : feedBit a k < 2 := by
    unfold feedBit
    rw [show 1=2^1-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hh := Bool.eq_iff_iff.mp he
  simp only [beq_iff_eq,decide_eq_true_eq] at hh
  omega

def restoring (a b : Mag) : ℕ → State
  | 0 => ⟨zeroPair,zeroPair,False⟩
  | k+1 => step b (feedBit a (191-k)) (restoring a b k)

theorem restoring_prefix (a b : Mag) (hk : k ≤ 192) :
    restoring a b k = divideLoop b k (a.val*R / 2^(192-k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [restoring,ih (by omega),divideLoop,feed_bit a (by omega),
      show 192-(k+1) = 191-k by omega,Nat.div_div_eq_div_mul,← pow_succ,
      show 191-k+1=192-k by omega]

theorem restoring_eq (a b : Mag) : restoring a b 192 = division a b := by
  simp [restoring_prefix a b le_rfl,division]

def setBit (t : Mag) (i : ℕ) : Mag :=
  if 64 ≤ i then ⟨t.lo,limb (t.hi.val ||| (1 <<< (i-64)))⟩
  else ⟨limb (t.lo.val ||| (1 <<< i)),t.hi⟩

theorem set_bit (t : Mag) (i : ℕ) : setBit t i = trial t i := by
  have hl : t.val % 2^64 = t.lo.val := by
    rw [Pair.val,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt t.lo.isLt
  have hh : t.val / 2^64 = t.hi.val := by
    rw [Pair.val,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt t.lo.isLt,zero_add]
  have hx (a : U) : limb a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  rw [setBit,trial,splitMag]
  rw [show limb (t.val ||| 2^i) = limb ((t.val ||| 2^i)%2^64) by
    apply Fin.ext; exact (Nat.mod_mod _ _).symm]
  unfold R FixedPoint.Limbs.radix
  rw [Nat.or_mod_two_pow,Nat.or_div_two_pow,hl,hh]
  split
  · rename_i h
    rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow _ h),Nat.or_zero,hx,Nat.shiftLeft_eq,one_mul,
      show 2^i / 2^64 = 2^(i-64) by
        conv => lhs; lhs; rhs; rw [← Nat.sub_add_cancel h]
        rw [pow_add,Nat.mul_div_cancel _ (by positivity)]]
  · rename_i h
    have ht := Nat.pow_lt_pow_right (by decide : 1<2) (lt_of_not_ge h)
    rw [Nat.mod_eq_of_lt ht,Nat.div_eq_of_lt ht,Nat.or_zero,hx,Nat.shiftLeft_eq,one_mul]

def sqrtBits (a : Mag) : ℕ → Mag → Mag
  | 0,t => t
  | k+1,t => let u := setBit t k; sqrtBits a k (if test u a then u else t)

theorem sqrt_bits (a t : Mag) (k : ℕ) : sqrtBits a k t = sqrtLoop a k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [sqrtBits,set_bit,sqrtLoop,ih]

def signedCast (a : ℤ) : U := ⟨(a % ↑R).toNat,by
  unfold R FixedPoint.Limbs.radix;omega⟩

def integer (a : ℤ) := Q.raw (if a < 0 then 0 - signedCast a else signedCast a) 0 (decide (a < 0))

theorem integer_eq (a : ℤ) (ha : |a| ≤ 2^63) : integer a = Q.int a := by
  have h : (if a < 0 then 0 - signedCast a else signedCast a) = limb a.natAbs := by
    rw [abs_le] at ha
    apply Fin.ext
    split <;> simp only [signedCast,Fin.sub_def,Fin.val_zero,limb]
    all_goals unfold R FixedPoint.Limbs.radix;omega
  rw [integer,h,Q.int]

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
