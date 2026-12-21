import PE.ExpLUT.Practical.Reliability.CalendarPair

/-! Exact bit selection and 70 high-word multiplications in the block CDT. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Lookup
open IntegerTable

def packMagnitude (x : ℕ) : Pair := ⟨UInt64.ofNat (x/2^64),UInt64.ofNat x⟩

def factorBit (p : Pair) (i : Fin 70) :=
  let x := if i.val < 64 then p.lo else p.hi
  ((x >>> UInt64.ofNat (i.val &&& 63)) &&& 1) == 1

theorem bit_low (x : UInt64) (i : ℕ) (hi : i < 64) :
    (((x >>> UInt64.ofNat i) &&& 1) == 1) = x.toNat.testBit i := by
  rw [Bool.eq_iff_iff,beq_iff_eq,← UInt64.toNat_inj,UInt64.toNat_and,
    UInt64.toNat_shiftRight,UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt hi, Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  change x.toNat / 2^i &&& (2^1-1) = 1 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem factorBit_eq (x : ℕ) (i : Fin 70) :
    factorBit (packMagnitude x) i = x.testBit i.val := by
  rw [factorBit, show (63 : ℕ) = 2^6-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have h : i.val < 70 := i.isLt
  dsimp only [packMagnitude]
  split
  · rename_i hi
    rw [Nat.mod_eq_of_lt hi,bit_low _ _ hi,UInt64.toNat_ofNat',Nat.testBit_mod_two_pow]
    simp [hi]
  · rename_i hi
    have j : i.val % 2^6 = i.val-64 := by omega
    rw [j,bit_low _ _ (by omega),UInt64.toNat_ofNat',Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow,Nat.sub_add_cancel (by omega)]
    simp [show i.val-64 < 64 by omega]

variable (A : Parameters)

def multiply (p : Pair) (x : UInt64) (i : Fin 70) :=
  if factorBit p i then Uniform.high x (UInt64.ofNat (A.factors i).val) else x

theorem multiply_eq (v : ℕ) (l : List (Fin 70)) (x : UInt64) :
    (l.foldl (multiply A (packMagnitude v)) x).toNat =
      l.foldl (fun w i => if v.testBit i.val then w*(A.factors i).val / unit else w) x.toNat := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons,ih,multiply,factorBit_eq]
    split
    · rw [Uniform.high_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (A.factors i).isLt]
      rfl
    · rfl

/-- Both the bad-magnitude branch and the high-limb cutoff are explicit. -/
def mass (t : ℕ) : UInt64 :=
  if t ≥ 2^128 ∨ (packMagnitude t).hi ≥ 10 then 0 else
    let a := (t*t/unit)*(2^63)/unit
    (List.finRange 70).foldl (multiply A (packMagnitude a)) Uniform.top

theorem halfProduct (t : ℕ) : (t*t/unit)*(2^63)/unit = t*t/unit/2 := by
  unfold unit
  omega

theorem mass_guard (t : ℕ) :
    (t ≥ 2^128 ∨ (packMagnitude t).hi ≥ 10) ↔ t ≥ 10*unit := by
  simp only [ge_iff_le,UInt64.le_iff_toNat_le,packMagnitude,UInt64.toNat_ofNat']
  change 2^128 ≤ t ∨ 10 ≤ (t/2^64)%2^64 ↔ _
  unfold unit
  omega

def pointMass (z : ℤ) :=
  mass A ((z * unit - A.center).natAbs * (unit^2 / A.sigma) / unit)

theorem pointMass_eq (z : ℤ) : (pointMass A z).toNat = weight A z := by
  simp only [pointMass,mass,mass_guard,halfProduct,weight]
  split
  · rfl
  rw [multiply_eq,Uniform.top_value]; rfl

#print axioms pointMass_eq
end Lookup

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
