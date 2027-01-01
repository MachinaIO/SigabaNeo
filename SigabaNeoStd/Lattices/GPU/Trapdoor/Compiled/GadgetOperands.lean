import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStage

/-!
# Two-word products and tests of loop indices

The positional numerator may exceed 64 bits. The unsigned high half of
the low-word product is added to the low half of the high-word product.
The actual digit, by contrast, fits in a signed word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open LiftFix (lo hi)
open Distance (signed)

variable {x v : ℤ} {i e a b c : ℕ}

/-- The signed high word of the product at the lift centre. -/
theorem product_high {x : ℤ} {D : ℕ} (hx : -2^63 ≤ x ∧ x < 2^63) (hD : D < 2^63) :
    (AluOp.mulHi 64 true).apply [lo x,D] = hi (x * D) := by
  have d : Lachesis.toInt 64 D = D := by
    unfold Lachesis.toInt
    split <;> omega
  simp only [AluOp.apply,Lachesis.product,ite_true,signed hx,d]

theorem cast_lo (x : ℤ) : (lo x : ℤ) = x % 2^64 := by unfold lo ofInt; omega

theorem mul_low (x : ℤ) (a : ℕ) : (AluOp.mulLo 64).apply [lo x,a] = lo (x*a) := by
  change lo x * a % 2^64 = _
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mod,Int.natCast_mul,cast_lo,cast_lo]
  change (x % 2^64 * (a:ℤ)) % 2^64 = (x * (a:ℤ)) % 2^64
  rw [Int.mul_emod,Int.emod_emod,← Int.mul_emod]

theorem mul_high (x : ℤ) (ha : a < 2^64) :
    (AluOp.add 64).apply [(AluOp.mulHi 64 false).apply [lo x,a],
      (AluOp.mulLo 64).apply [hi x,a]] = hi (x*a) := by
  have decomp : x * (a:ℤ) =
      (((lo x * a : ℕ) : ℤ) + (x/2^64 * a) * 2^64) := by
    rw [Int.natCast_mul,cast_lo]
    calc x * (a:ℤ) = (x % 2^64 + 2^64 * (x/2^64)) * (a:ℤ) :=
            congrArg (· * (a:ℤ)) (Int.emod_add_mul_ediv x (2^64)).symm
      _ = _ := by ring
  have H := mul_low (x / 2^64) a
  change (AluOp.mulLo 64).apply [hi x,a] = _ at H
  rw [H]
  simp only [AluOp.apply,Lachesis.product,Bool.false_eq_true,ite_false,
    Nat.mod_eq_of_lt (Hint.lo_lt x),Nat.mod_eq_of_lt ha]
  unfold hi
  rw [decomp,Int.add_mul_ediv_right _ _ (by decide)]
  unfold lo ofInt
  omega

theorem widen32 (ha : a < 2^32) : (AluOp.cvt 64 32 false).apply [a] = a := by
  simp only [AluOp.apply,Bool.false_eq_true,ite_false]
  omega

theorem narrow32 (ha : a < 2^32) : (AluOp.cvt 32 64 false).apply [a] = a := by
  simp only [AluOp.apply,Bool.false_eq_true,ite_false]
  omega

theorem negative (hv : |v| < 2^127) :
    (AluOp.setp .lt 64 true).apply [hi v,0] = Hint.sign v := by
  have := abs_lt.mp hv
  have top : -2^63 ≤ v / 2^64 ∧ v / 2^64 < 2^63 := by omega
  have neg : v / 2^64 < 0 ↔ v < 0 := by omega
  simp only [AluOp.apply,Cmp.on,Cmp.test,ite_true,show hi v = lo (v / 2^64) from rfl,
    signed top,show Lachesis.toInt 64 0 = 0 from rfl,neg,Hint.sign,Hint.negative]
  by_cases h : v < 0 <;> simp [h]

theorem less (hi : i < 2^32) (he : e < 2^32) :
    (AluOp.setp .lt 32 false).apply [i,e] = before i e := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,before,
    show ∀ b : Bool, b.toNat = if b = true then 1 else 0 from by intro b; cases b <;> rfl,
    decide_eq_true_eq]
  split_ifs <;> omega

theorem greater (hi : i < 2^32) (he : e < 2^32) :
    (AluOp.setp .gt 32 false).apply [i,e] = before e i := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,before,
    show ∀ b : Bool, b.toNat = if b = true then 1 else 0 from by intro b; cases b <;> rfl,
    decide_eq_true_eq]
  split_ifs <;> omega

theorem equal (hi : i < 2^31) (he : e < 2^31) :
    (AluOp.setp .eq 32 true).apply [i,e] = (decide (i = e)).toNat := by
  have I : Lachesis.toInt 32 i = i := by unfold Lachesis.toInt; split <;> omega
  have E : Lachesis.toInt 32 e = e := by unfold Lachesis.toInt; split <;> omega
  simp [AluOp.apply,Cmp.on,Cmp.test,I,E,Bool.toNat]

theorem select (p : Prop) [Decidable p] (a b : ℕ) :
    AluOp.selp.apply [a,b,(decide p).toNat] = if p then a else b := by
  by_cases h : p <;> simp [AluOp.apply,h]

theorem choose (hi : i < 2^31) (he : e < 2^31) (a b c : ℕ) :
    AluOp.selp.apply [a,AluOp.selp.apply [b,c,(AluOp.setp .eq 32 true).apply [i,e]],
      (AluOp.setp .lt 32 false).apply [i,e]] =
        if i < e then a else if i = e then b else c := by
  rw [equal hi he,less (by omega) (by omega),before,select,select]

theorem square (ha : a < 2^32) : (AluOp.mulWide 32 false).apply [a,a] = a*a := by
  have h := Nat.mul_lt_mul_of_lt_of_lt ha ha
  simp only [AluOp.apply,Lachesis.product,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt ha,
    ofInt]
  omega

theorem prev (ha : a < 2013265921) (hb : b < 2^63) (hle : a*a ≤ b) :
    (AluOp.sub 64).apply [b,(AluOp.mulWide 32 false).apply [a,a]] = b - a*a := by
  rw [square (by omega)]
  simp only [AluOp.apply,ofInt]
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update
