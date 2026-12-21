import ExpLUT.DigitCode

/-! Signed, biased shifts in the unrolled balanced-digit routine. The
operands of the quotient shifts are exact multiples of 1024. The logical
shift in the parity test therefore needs only one surviving low bit. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (Tower unroll Gives)

def InRange (x : Int) := -2^31 ≤ x ∧ x < 2^31
def low (x : Nat) := AluOp.apply (.and 64) [x,1023]
def sar (x n : Nat) := AluOp.apply (.shr 64 true) [x,n]
def bias (x : Nat) := add x (shr (sar x 63) 54)
def parity (x : Nat) := AluOp.apply (.and 64) [shr (bias x) 10,1]
def stepBit (r b : Nat) :=
  let gt := AluOp.apply (.setp .gt 64 false) [r,512]
  let eq := AluOp.apply (.setp .eq 64 true) [r,512]
  let odd := AluOp.apply (.setp .eq 64 false) [b,1]
  AluOp.apply (.or 1) [gt,AluOp.apply (.and 1) [eq,odd]]
def extend (x : Nat) := AluOp.apply (.or 64) [x,18446744073709550592]
def takeDigit (x : Nat) := sel (extend (low x)) (low x) (stepBit (low x) (parity (sub x (low x))))
def nextWord (x : Nat) := sar (bias x) 10

private theorem lowEq (x : Int) : low (ofInt 64 x) = (x%1024).toNat := by
  change ((ofInt 64 x &&& (2^10-1))%2^64) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold ofInt
  omega

private theorem extEq {r : Nat} (hr : r < 1024) :
    extend r = ofInt 64 (r-1024) := by
  change (r ||| (2^10*18014398509481983))%2^64 = _
  rw [Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt (show r < 2^10 from hr)]
  unfold ofInt
  omega

private theorem bitEq {r b : Nat} (hr : r < 1024) (hb : b ≤ 1) :
    stepBit r b = if 2*r > 1024 ∨ (2*r = 1024 ∧ b = 1) then 1 else 0 := by
  have gt : AluOp.apply (.setp .gt 64 false) [r,512] = if 512 < r then 1 else 0 := by
    simp [AluOp.apply,Cmp.on,Cmp.test]; split_ifs <;> omega
  have eq : AluOp.apply (.setp .eq 64 true) [r,512] = if r = 512 then 1 else 0 := by
    simp [AluOp.apply,Cmp.on,Cmp.test,toInt]; split_ifs <;> omega
  have odd : AluOp.apply (.setp .eq 64 false) [b,1] = if b = 1 then 1 else 0 := by
    simp [AluOp.apply,Cmp.on,Cmp.test]; split_ifs <;> omega
  unfold stepBit
  rw [gt,eq,odd]
  split_ifs <;> first | rfl | omega

private theorem shiftEq {x : Int} (hx : -2^32 ≤ x ∧ x < 2^32)
    (exactDiv : x%1024 = 0) :
    nextWord (ofInt 64 x) = ofInt 64 (x/1024) ∧
    parity (ofInt 64 x) = (x/1024%2).toNat := by
  have signed : toInt 64 (ofInt 64 x) = x := by
    unfold toInt ofInt
    split <;> omega
  have corr : shr (sar (ofInt 64 x) 63) 54 = if x < 0 then 1023 else 0 := by
    change (ofInt 64 (toInt 64 (ofInt 64 x) / 2^63)%2^64) >>> 54 = _
    rw [signed,Nat.shiftRight_eq_div_pow]
    unfold ofInt
    split <;> omega
  constructor
  · change ofInt 64 (toInt 64 (bias (ofInt 64 x)) / 1024) = _
    rw [bias,corr]
    simp only [toInt,ofInt,add,AluOp.apply]
    split_ifs <;> omega
  · change ((((bias (ofInt 64 x))%2^64) >>> 10) &&& 1)%2^64 = _
    rw [bias,corr,Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow]
    simp only [ofInt,add,AluOp.apply]
    split <;> omega

private theorem digitEq {x : Int} (small : InRange x) :
    takeDigit (ofInt 64 x) = ofInt 64 (balanced x) := by
  unfold InRange at small
  have diff : sub (ofInt 64 x) (x%1024).toNat = ofInt 64 (x-x%1024) := by
    simp [sub,AluOp.apply,ofInt]
    omega
  have rem : (x%1024).toNat < 1024 := by omega
  have h := (shiftEq (x := x-x%1024) (by omega) (by omega)).2
  rw [takeDigit,lowEq,diff,h,show (x-x%1024)/1024 = x/1024 by omega,
    bitEq rem (by omega),extEq rem]
  have cond : (2*(x%1024).toNat > 1024 ∨ (2*(x%1024).toNat = 1024 ∧ (x/1024%2).toNat = 1)) ↔
      2*(x%1024) > 1024 ∨ (2*(x%1024) = 1024 ∧ x/1024%2 = 1) := by omega
  have promote : ((x%1024).toNat : Int) = x%1024 := by omega
  simp only [sel,AluOp.apply,cond,promote,balanced]
  split
  · simp
  · simp [ofInt]; omega

private theorem stepEq {x : Int} (small : InRange x) :
    nextWord (sub (ofInt 64 x) (ofInt 64 (balanced x))) = ofInt 64 (quotient x) := by
  unfold InRange at small
  have diff : sub (ofInt 64 x) (ofInt 64 (balanced x)) = ofInt 64 (x-balanced x) := by
    simp [sub,AluOp.apply,ofInt]
    omega
  rw [diff]
  exact (shiftEq (x := x-balanced x) (by simp only [balanced]; split <;> omega)
    (by simp only [balanced]; split <;> omega)).1

private theorem signBit {x : Int} (small : InRange x) :
    stepBit (low (ofInt 64 x)) (parity (sub (ofInt 64 x) (low (ofInt 64 x)))) =
      if balanced x < 0 then 1 else 0 := by
  unfold InRange at small
  have diff : sub (ofInt 64 x) (x%1024).toNat = ofInt 64 (x-x%1024) := by
    simp [sub,AluOp.apply,ofInt]
    omega
  have rem : (x%1024).toNat < 1024 := by omega
  have h := (shiftEq (x := x-x%1024) (by omega) (by omega)).2
  rw [lowEq,diff,h,show (x-x%1024)/1024 = x/1024 by omega,
    bitEq rem (by omega)]
  have cond : (2*(x%1024).toNat > 1024 ∨ (2*(x%1024).toNat = 1024 ∧ (x/1024%2).toNat = 1)) ↔
      2*(x%1024) > 1024 ∨ (2*(x%1024) = 1024 ∧ x/1024%2 = 1) := by omega
  simp only [cond,balanced]
  split_ifs <;> omega

end Digit
open Digit

theorem digit_words {x : Int} (small : InRange x) :
    takeDigit (ofInt 64 x) = ofInt 64 (balanced x) ∧
    stepBit (low (ofInt 64 x)) (parity (sub (ofInt 64 x) (low (ofInt 64 x)))) =
      (if balanced x < 0 then 1 else 0) ∧
    nextWord (sub (ofInt 64 x) (ofInt 64 (balanced x))) = ofInt 64 (quotient x) :=
  ⟨digitEq small,signBit small,stepEq small⟩

#print axioms digit_words

theorem digit_bounds (x : Int) (small : InRange x) :
    -512 ≤ balanced x ∧ balanced x ≤ 512 ∧ InRange (quotient x) := by
  unfold InRange at *
  simp only [quotient,balanced]
  split <;> omega

#print axioms digit_bounds

namespace Digit

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]

private theorem atReg (s : S) (d x : Nat) :
    (s.set d x).regs d = some x := by simp [TState.set]

private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl

end Digit

theorem digit_step {s : S} {e : E} {d r : Nat} {x : Int} {tail tr cut}
    (small : InRange x) (_big : 64 < d) (lt : r < d)
    (input : s.regs r = some (ofInt 64 x))
    (cont : ∀ t : S, (∀ i : Nat, i < d → i ≠ 64 → t.regs i = s.regs i) →
        t.regs 64 = some (ofInt 64 (balanced x)) → Cert e cut t tail tr) :
    Cert e cut s (balancedCode d r ++ tail) tr := by
  simp only [balancedCode,List.cons_append,List.nil_append]
  iterate 14 lowerALU
  refine cont _ ?_ ?_
  · intro i hi ne
    simp (disch := omega) only [nextReg,peek]
  · simp only [nextReg,atReg]
    exact congrArg some (digitEq small)

theorem digit_next {s : S} {e : E} {d : Nat} {x : Int} {tail tr cut}
    (small : InRange x)
    (input : s.regs d = some (sub (ofInt 64 x) (ofInt 64 (balanced x))))
    (cont : ∀ t : S, (∀ i : Nat, i ≤ d → t.regs i = s.regs i) →
        t.regs (d+4) = some (ofInt 64 (quotient x)) → Cert e cut t tail tr) :
    Cert e cut s (nextCode d ++ tail) tr := by
  simp only [nextCode,List.cons_append,List.nil_append]
  iterate 4 lowerALU
  refine cont _ ?_ ?_
  · intro i hi
    simp (disch := omega) only [nextReg,peek]
  · simp only [nextReg,atReg]
    exact congrArg some (stepEq small)

#print axioms digit_step
#print axioms digit_next
end ExpLUT
