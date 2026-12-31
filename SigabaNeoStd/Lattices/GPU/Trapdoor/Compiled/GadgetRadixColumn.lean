import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRadixTrace
import SigabaNeoStd.Lattices.GPU.Trapdoor.Scripts

/-!
# Slots and tape layout of one gadget column for any radix

The three scalar slots are the ones of `Geometric.columnScript`. An extra
digit and the lift read one or two words per trial, according to their
bucket sizes. A positional digit always reads one. Coefficient `i` owns
the words `j*1024+i` of the online tape, as in `GadgetStream`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.RadixTrace

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream Geometric
open scoped ENNReal
open Lanes

noncomputable section

variable {b n w : ℕ} (pr : Radix 2013265921 b n (G b) 0)

include pr in
theorem weight (i : ℕ) (hi : i < n) : b^(i+1) < 2013265921 :=
  (Nat.pow_le_pow_right (by have := pr.base; omega) hi).trans_lt pr.minimal

/-- A redundant high digit, `sample(0, 1, {1,1,G}, G/2, digit)`. -/
def extraSlot :=
  slot (Source.extra b) (gadget_scale pr.base) (Double.PTX.extra_supported pr.base)
    (le_max_left (stepWords (gadgetHalf b)) (stepWords (liftHalf b n)))

/-- The modular lift, `sample(-v, q, {lift_norm,1,G}, lift_bucket, lift)`. -/
def liftSlot (v : ZMod 2013265921) :=
  slot (Source.lift pr v) (lift_scale pr) (Double.PTX.lift_supported pr v)
    (le_max_right (stepWords (gadgetHalf b)) _)

/-- Digit `i+1` of the descending loop on the remainder `x`. -/
def digitSlot (i : ℕ) (hi : i < n) (x : ℤ) :=
  slot (Source.digit b i x pr.base (weight pr i hi)) (digit_scale pr i hi)
    (Double.PTX.digit_supported pr hi x) (digitStep_le b n)

theorem extra_words : (extraSlot pr).words = stepWords (gadgetHalf b) := rfl

theorem lift_words (v : ZMod 2013265921) : (liftSlot pr v).words = stepWords (liftHalf b n) :=
  rfl

theorem digit_words (i : ℕ) (hi : i < n) (x : ℤ) : (digitSlot pr i hi x).words = 1 := by
  change stepWords (digitHalf b) = 1
  unfold digitHalf stepWords
  split <;> decide

theorem stepWords_cases (h : ℕ) : stepWords h = 1 ∨ stepWords h = 2 := by
  unfold stepWords
  split <;> simp

/-- The syndrome left for the minimal prefix after the extra digits `y`. -/
def residue (b n : ℕ) {r : ℕ} (v : ZMod 2013265921) (y : ZV r) : ZMod 2013265921 :=
  v - (b:ZMod 2013265921)^(n+1) * (Digits.total b y : ZMod 2013265921)

theorem total_cons {r : ℕ} (z : ℤ) (y : ZV r) :
    Digits.total b (Fin.cons z y : ZV (r+1)) = z + b * Digits.total b y := by
  unfold Digits.total
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.cons_zero,Fin.val_succ,Fin.cons_succ,pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The running update of `sample_g`: subtract the digit times the
current scale, then multiply the scale by the radix. -/
theorem shift_cons {r : ℕ} (c v : ZMod 2013265921) (z : ℤ) (y : ZV r) :
    v - c * (Digits.total b (Fin.cons z y : ZV (r+1)) : ZMod 2013265921) =
      (v - c*(z:ZMod 2013265921)) - (c*b) * (Digits.total b y : ZMod 2013265921) := by
  rw [total_cons]
  push_cast
  ring

theorem residue_nil (v : ZMod 2013265921) (y : ZV 0) : residue b n v y = v := by
  simp [residue,Digits.total]

/-- `gadget_words` in `mp12.cuh`. -/
theorem stop_eq (b w : ℕ) :
    columnWords b w = (576+8*w) * columnStep b (Nat.clog b 2013265921 - 1) + 72 := rfl

/-- The contiguous section of the input tape used by this launch. -/
def online (b w : ℕ) (f : Tape) : Run.Online b w :=
  Layout.online b w (f.window 0 (Layout.onlineWords b w))

/-- The words inspected by coefficient `i` are one row apart in memory. -/
def words (b w : ℕ) (f : Tape) (i : ℕ) : Tape :=
  fun j => if j < columnWords b w then f (j*1024+i) else 0

theorem words_at (f : Tape) {i j : ℕ} (hj : j < columnWords b w) :
    words b w f i j = f (j*1024+i) := by
  simp only [words,hj,ite_true]

/-- Every word read below the stop lies in the online allocation. -/
theorem index_lt {i j : ℕ} (hj : j < columnWords b w) (hi : i < 1024) :
    j*1024+i < Layout.onlineWords b w := by
  unfold Layout.onlineWords
  nlinarith

/-- A prefix of a trial below the stop consists of strided words. -/
theorem take_words (f : Tape) {i k c : ℕ} (fit : k+c ≤ columnWords b w) (t : Fin c) :
    (cursor (words b w f i) (columnWords b w) k).take c t = f ((k+t.val)*1024+i) := by
  rw [cursor_take]
  exact words_at f (by omega)

theorem start (f : Tape) (i : Fin 1024) :
    cursor (words b w f i.val) (columnWords b w) 0 =
      Lanes.Cursor.ofTape (online b w f (Fintype.equivFin _ ((),i))) := by
  unfold online Lanes.Cursor.ofTape cursor
  congr 1
  funext j
  by_cases hj : j < columnWords b w
  · simp only [words,hj,ite_true,dite_true,Layout.online_at,Tape.window,Nat.zero_add]
    exact congrArg f (by simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm])
  · simp only [words,hj,ite_false,dite_false]

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.RadixTrace
