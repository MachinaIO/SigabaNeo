import PE.ExpLUT.Practical.FastWords.Units
import PE.ExpLUT.Practical.FastWords.Roots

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
open scoped Classical

def squareHalf (t : Q) := (t.times t).times (fraction (limb (2^63)))

theorem square_half {t : Q} (h : NatRep t n) (hn : n < 10*R) :
    NatRep (squareHalf t) (n*n/R/2) := by
  have hu : n*n/R < 100*R := by
    have he := Nat.mul_lt_mul_of_lt_of_lt hn hn
    unfold R FixedPoint.Limbs.radix at *
    omega
  have hh : NatRep (fraction (limb (2^63))) (2^63) := by
    rw [← show (limb (2^63)).val = 2^63 by decide]
    exact (frac_rep _).good
  have eq (x : ℕ) : x*2^63/R = x/2 := by unfold R FixedPoint.Limbs.radix;omega
  have he := (h.times h (hu.trans (by decide))).times hh
    (by rw [eq];exact (Nat.div_le_self _ _).trans_lt (hu.trans (by decide)))
  rw [eq] at he
  exact he

def maskBit (a : Mag) (i : ℕ) : Bool :=
  let word := if i < 64 then a.lo else a.hi
  (word.val >>> (i &&& 63) &&& 1) == 1

theorem mask_bit (a : Mag) {i : ℕ} (hi : i < 128) :
    maskBit a i = a.val.testBit i := by
  have hl : a.lo.val = a.val % 2^64 := by
    have hh := a.lo.isLt
    unfold FixedPoint.Limbs.Pair.val
    unfold FixedPoint.Limbs.radix at *
    omega
  have hh : a.hi.val = a.val / 2^64 := by
    have hh := a.lo.isLt
    unfold FixedPoint.Limbs.Pair.val
    unfold FixedPoint.Limbs.radix at *
    omega
  have h (z k : ℕ) : ((z >>> k &&& 1) == 1) = z.testBit k := by
    rw [show 1 = 2^1-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
      Nat.testBit_eq_decide_div_mod_eq]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [maskBit]
  rw [h,show 63 = 2^6-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  split
  · rename_i e
    rw [hl,Nat.mod_eq_of_lt e,Nat.testBit_mod_two_pow]
    simp [e]
  · rw [hh,Nat.testBit_div_two_pow,show i%2^6+64 = i by omega]

def massStep (a : Mag) (f : Factors) (w : U) (i : Fin 70) :=
  if maskBit a i.val then (FixedPoint.Limbs.wide w (f i)).hi else w

theorem mass_fold (a : Mag) (f : Factors) (w : U) (l : List (Fin 70)) :
    (l.foldl (massStep a f) w).val = l.foldl (fun y i =>
      if a.val.testBit i.val then y * (f i).val / unit else y) w.val := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,massStep,mask_bit a (i.isLt.trans (by decide))]
    split <;> rfl

def mass (t : Q) (f : Factors) : U :=
  if t.bad ∨ 10 ≤ t.mag.hi.val then 0 else
    (List.finRange 70).foldl (massStep (squareHalf t).mag f) (limb (R-1))

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
