import SigabaNeoStd.Circuit.Unsigned.Word

/-! A high-to-low OR scan for the mask from the leading one to bit zero.
The input word is connected once. Reversing the static wiring lets the
ordinary scan visit the most significant bit first. -/

namespace SigabaNeo.Fixed

set_option autoImplicit false
namespace Net

private def flipPins (n : ℕ) : Net (.vec n) (.vec n) :=
  assemble (fun i ↦ .get (n-1-i)) n

private theorem flipped {n : ℕ} (x : BitVec n) :
    (flipPins n).eval x = x.reverse := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [flipPins,assemble_get _ _ _ _ hi,eval,BitVec.getLsbD_reverse,BitVec.getMsbD_eq_getLsbD,
    decide_eq_true hi,Bool.true_and]

private theorem twice {n : ℕ} (x : BitVec n) : x.reverse.reverse = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_reverse,BitVec.getMsbD_eq_getLsbD,BitVec.getLsbD_reverse,
    BitVec.getMsbD_eq_getLsbD,decide_eq_true hi,decide_eq_true (by omega : n-1-i < n),
    Bool.true_and,Bool.true_and,show n-1-(n-1-i) = i by omega]

private def propagate : Cell :=
  .seq (.seq (.pair (.seq .fst inv) (.seq (.seq .snd .snd) inv)) .nand) (.pair .id .id)

private theorem cell_eq (a b c : Bool) :
    propagate.eval (a,b,c) = (a || c,a || c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem more (x j : ℕ) :
    (x.testBit j || decide (2^(j+1) ≤ x)) = decide (2^j ≤ x) := by
  by_cases h : x < 2^j
  · rw [Nat.testBit_lt_two_pow h,decide_eq_false (not_le.mpr h),
      decide_eq_false (show ¬ 2^(j+1) ≤ x by rw [pow_succ]; omega)]; rfl
  rw [decide_eq_true (le_of_not_gt h)]
  by_cases high : 2^(j+1) ≤ x
  · rw [decide_eq_true high,Bool.or_true]
  have e : x/2^j = 1 := by
    rw [pow_succ] at high
    apply Nat.div_eq_of_lt_le <;> omega
  rw [Nat.testBit_eq_decide_div_mod_eq,e]
  rfl

def fill (n : ℕ) : Net (.vec n) (.vec n) :=
  .seq (flipPins n) (.seq (.pair (.pair .id .id) (.lit false))
    (.seq (.scan propagate propagate) (.seq .snd (flipPins n))))

theorem fill_spec {n : ℕ} (x : BitVec n) :
    ((fill n).eval x).toNat = 2^(Nat.clog 2 (x.toNat+1))-1 := by
  let k := Nat.clog 2 (x.toNat+1)
  let z := BitVec.ofNat n (2^k-1)
  have e : (fill n).eval x = z := by
    simp only [fill,eval,flipped,ite_self]
    suffices (BitVec.iunfoldr (fun (i : Fin n) c ↦
        propagate.eval (x.reverse.getLsbD i, x.reverse.getLsbD i, c)) false).2 = z.reverse by
      rw [this,twice]
    apply BitVec.iunfoldr_replace_snd (fun i ↦ decide (2^(n-i) ≤ x.toNat)) _ _
      (decide_eq_false (not_le.mpr x.isLt))
    intro i
    have h : n-1-i.val < n := by omega
    rw [cell_eq,← BitVec.getLsbD_eq_getElem i.isLt]
    simp only [BitVec.getLsbD_reverse,BitVec.getMsbD_eq_getLsbD,decide_eq_true i.isLt,
      Bool.true_and,z,BitVec.getLsbD_ofNat,decide_eq_true h,Nat.testBit_two_pow_sub_one]
    rw [show n-i.val = n-1-i.val+1 by omega,← BitVec.testBit_toNat,more,
      show n-(i.val+1) = n-1-i.val by omega]
    simp only [k,Nat.lt_clog_iff_pow_lt (by decide : 1 < 2),Nat.lt_succ_iff]
  have h : k ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr x.isLt
  have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := Nat.two_pow_pos k; omega)]

theorem fill_work (n : ℕ) : (fill n).schedule.count = 3*n := by
  have wiring : (flipPins n).schedule.count = 0 := assemble_free _ (fun _ ↦ rfl) _
  change (flipPins n).schedule.count + (0 + ((min 1 n * 3 + (n-1)*3) +
    (0 + (flipPins n).schedule.count))) = _
  omega
end Net

namespace Unsigned.Word
open Paper

variable {C : Context} {n : ℕ}

def fill (a : Word C n) : Word C n where
  net := .seq a.net (Net.fill n)
  term := .sub (.pow (.nat 2) (.clog (.add a.term (.nat 1)))) (.nat 1)
  exact x := by simp only [Net.eval,Net.fill_spec,Term.eval,a.exact]

theorem fill_eq (a : Word C n) (r : C.Input) :
    (a.fill.bits r).toNat = 2^(Nat.clog 2 ((a.bits r).toNat+1))-1 := Net.fill_spec _

theorem fill_work (a : Word C n) :
    a.fill.net.schedule.count = a.net.schedule.count + 3*n :=
  congrArg (a.net.schedule.count + ·) (Net.fill_work n)

end Unsigned.Word
end SigabaNeo.Fixed
