import SigabaNeoStd.Lattices.GPU.Runtime.Shape
import SigabaNeoStd.Lattices.GPU.Runtime.Coordinates

namespace SigabaNeo.Lattices.GPU.Runtime.Mixed
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

/-! A normalized mixed-radix input. The prefix product and its canonical
representative specify both conversions without reference to PTX registers.
The normalization and inverse factors are the words in the input table. -/

structure Series where
  q : ℕ → ℕ
  raw : ℕ → ℕ
  factor : ℕ → ℕ
  inv : ℕ → ℕ

def carry (q x : ℕ) (bit : Bool) := decide (q ≤ 2*x+bit.toNat)

namespace Series
variable (s : Series)

def weight (s : Series) : ℕ → ℕ
  | 0 => 1
  | k+1 => s.weight k*s.q k
def normalized (k : ℕ) := s.factor k*s.raw k%s.q k
def diff (k y : ℕ) := (s.normalized k+s.q k-y)%s.q k
def recover (k y : ℕ) := s.inv k*s.diff k y%s.q k
def value (s : Series) : ℕ → ℕ
  | 0 => 0
  | k+1 => s.value k+s.weight k*s.recover k (s.value k%s.q k)
def digit (k : ℕ) := s.recover k (s.value k%s.q k)

def fold (n x : ℕ) := s.value n+s.weight n*x
def eval (p n x : ℕ) := s.fold n x%p

def quotient (t k : ℕ) := t*s.value k/s.weight k
def half (t k : ℕ) := decide (s.weight k ≤ 2*(t*s.value k%s.weight k))
def rounded (t k : ℕ) := (s.quotient t k+(s.half t k).toNat)%t
def negative (k : ℕ) := decide (s.weight k ≤ 2*s.value k)

def Positive (n : ℕ) := ∀ k < n, 0 < s.q k

variable {s} {n k x p t : ℕ}

theorem digit_lt (s : Series) (pos : 0 < s.q k) : s.digit k < s.q k :=
  Nat.mod_lt _ pos

theorem step (s : Series) (k : ℕ) :
    s.value (k+1) = s.value k+s.weight k*s.digit k := rfl

theorem fold_zero (s : Series) (x : ℕ) : s.fold 0 x = x := by simp [fold,weight,value]
theorem fold_top (s : Series) (n : ℕ) : s.fold n 0 = s.value n := by simp [fold]
theorem fold_step (s : Series) (k x : ℕ) : s.fold (k+1) x = s.fold k (s.q k*x+s.digit k) := by
  rw [fold,fold,step,weight];ring

theorem eval_zero (s : Series) (lt : x < p) : s.eval p 0 x = x := by
  rw [eval,fold_zero,Nat.mod_eq_of_lt lt]
theorem eval_top (s : Series) (n p : ℕ) : s.eval p n 0 = s.value n%p := by rw [eval,fold_top]
theorem eval_step (s : Series) (p k x : ℕ) :
    s.eval p (k+1) x = s.eval p k ((s.q k*x+s.digit k)%p) := by
  rw [eval,eval,fold_step,fold,fold,Nat.add_mod,Nat.mul_mod]
  conv => rhs;rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem Positive.take (h : s.Positive n) (hk : k ≤ n) : s.Positive k :=
  fun _ lt => h _ (lt.trans_le hk)

theorem Positive.below (h : s.Positive n) : s.value n < s.weight n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have lt := ih (h.take (Nat.le_succ _))
    have d := Nat.mul_le_mul_left (s.weight n) (s.digit_lt (h n (Nat.lt_succ_self n)))
    rw [Nat.mul_succ] at d
    rw [step,weight];omega

theorem Positive.pos (h : s.Positive n) : 0 < s.weight n :=
  Nat.zero_lt_of_lt h.below

theorem Positive.lower (h : s.Positive n) (ht : 0 < t) :
    s.quotient t n < t :=
  (Nat.div_lt_iff_lt_mul h.pos).mpr (Nat.mul_lt_mul_of_pos_left h.below ht)

theorem Positive.sign (h : s.Positive n) : s.half 1 n = s.negative n := by
  rw [half,one_mul,Nat.mod_eq_of_lt h.below];rfl

end Series

end SigabaNeo.Lattices.GPU.Runtime.Mixed
