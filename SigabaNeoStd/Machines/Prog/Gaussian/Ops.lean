import SigabaNeoStd.Machines.Prog.WordModBlocks
import SigabaNeoStd.Machines.Prog.ExactOblivious

/-!
# Digit operations and flag programs for comparison-driven samplers

A flag is a word of one bit. Every program here is one primitive, or a branch on the first bit of
a tape between two primitives with the same skeleton, so it is oblivious and never lengthens a
word.

* `ltOp`: the borrow chain of a subtraction; the first digit of the result is the comparison
  (`hd_ltOp`).
* `andF a f`, `andNotF a f`, `orF a f`, `xorF a f`: update the flag `a` with the first bit of `f`.
* `selF f r n`: `r := n` when the first bit of `f` is set.
-/

namespace SigabaNeo.Tape

open Cslib

variable {k : ℕ}

/-! ### Digit operations -/

/-- The borrow chain of a subtraction: every digit of the result is the borrow out of it. -/
def ltOp : DigitOp := fun x y c =>
  ((!x && y) || (c && !(xor x y)), (!x && y) || (c && !(xor x y)))

/-- Complement every digit. -/
def notOp : DigitOp := fun x _ _ => (!x, false)

/-- Write `true` everywhere. -/
def onesOp : DigitOp := fun _ _ _ => (true, false)

theorem carryOp_ltOp_fst (a b : List Bool) : (carryOp ltOp a b).1 = (carryOp subBit a b).1 := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [carryOp, ltOp, subBit, ih]

theorem hd_carryOp_ltOp (x : Bool) (xs b : List Bool) :
    hd (carryOp ltOp (x :: xs) b).2 = (carryOp ltOp (x :: xs) b).1 := by
  simp [carryOp, ltOp, hd]

/-- **Comparison**: the first digit of the borrow chain of words of equal positive length. -/
theorem hd_ltOp {a b : List Bool} (h : a.length = b.length) (ha : a ≠ []) :
    hd (carryOp ltOp a b).2 = decide (bitsVal a < bitsVal b) := by
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, a = x :: xs := by
    cases a with
    | nil => exact absurd rfl ha
    | cons x xs => exact ⟨x, xs, rfl⟩
  rw [hd_carryOp_ltOp, carryOp_ltOp_fst, subC_borrow _ _ h]

theorem carryOp_notOp_one (x : Bool) (ys : List Bool) : (carryOp notOp [x] ys).2 = [!x] := rfl

theorem carryOp_onesOp_one (x : Bool) (ys : List Bool) : (carryOp onesOp [x] ys).2 = [true] := rfl

theorem carryOp_zeroOp_one (x : Bool) (ys : List Bool) :
    (carryOp Prog.zeroOp [x] ys).2 = [false] := rfl

namespace Prog

/-! ### Flags -/

/-- `a := a ∧ hd f`. -/
def andF (a f : Fin k) : Prog k :=
  ifBit f (prim (.carry keepOp a a)) (prim (.carry zeroOp a a))

/-- `a := a ∧ ¬ hd f`. -/
def andNotF (a f : Fin k) : Prog k :=
  ifBit f (prim (.carry zeroOp a a)) (prim (.carry keepOp a a))

/-- `a := a ∨ hd f`. -/
def orF (a f : Fin k) : Prog k :=
  ifBit f (prim (.carry onesOp a a)) (prim (.carry keepOp a a))

/-- `a := a ⊕ hd f`. -/
def xorF (a f : Fin k) : Prog k :=
  ifBit f (prim (.carry notOp a a)) (prim (.carry keepOp a a))

/-- `r := n` when the first bit of `f` is set. -/
def selF (f r n : Fin k) : Prog k :=
  ifBit f (prim (.carry takeOp' r n)) (prim (.carry keepOp r n))

theorem run_andF (a f : Fin k) (s : Store k) (x : Bool) (ha : s a = [x]) :
    run (andF a f) s = Function.update s a [x && hd (s f)] := by
  simp only [andF, run_ifBit, run_prim, Prim.apply, ha]
  cases hd (s f) <;> simp only [carryOp_keepOp, carryOp_zeroOp_one] <;> simp

theorem run_andNotF (a f : Fin k) (s : Store k) (x : Bool) (ha : s a = [x]) :
    run (andNotF a f) s = Function.update s a [x && !hd (s f)] := by
  simp only [andNotF, run_ifBit, run_prim, Prim.apply, ha]
  cases hd (s f) <;> simp only [carryOp_keepOp, carryOp_zeroOp_one] <;> simp

theorem run_orF (a f : Fin k) (s : Store k) (x : Bool) (ha : s a = [x]) :
    run (orF a f) s = Function.update s a [x || hd (s f)] := by
  simp only [orF, run_ifBit, run_prim, Prim.apply, ha]
  cases hd (s f) <;> simp only [carryOp_keepOp, carryOp_onesOp_one] <;> simp

theorem run_xorF (a f : Fin k) (s : Store k) (x : Bool) (ha : s a = [x]) :
    run (xorF a f) s = Function.update s a [xor x (hd (s f))] := by
  simp only [xorF, run_ifBit, run_prim, Prim.apply, ha]
  cases hd (s f) <;> simp only [carryOp_keepOp, carryOp_notOp_one] <;> simp

theorem run_selF (f r n : Fin k) (s : Store k) (h : (s r).length = (s n).length) :
    run (selF f r n) s = Function.update s r (if hd (s f) = true then s n else s r) := by
  simp only [selF, run_ifBit, run_prim, Prim.apply]
  split_ifs
  · rw [carryOp_takeOp' _ _ h]
  · rw [carryOp_keepOp]

end Prog

end SigabaNeo.Tape
