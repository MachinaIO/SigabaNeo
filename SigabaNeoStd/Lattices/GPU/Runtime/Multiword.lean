import SigabaNeoStd.Lattices.GPU.Runtime.Wide
import SigabaNeoStd.Lattices.GPU.Runtime.Digits

namespace SigabaNeo.Lattices.GPU.Runtime.Multiword
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

/-! Sign-and-magnitude integers. The sign word is followed by an arbitrary
number of little-endian magnitude words. Compute the residue by reading
the most significant word first, retaining just one word of state. -/
open DoubleWord Reduction
local notation "B" => (2^64 : ℕ)

def digit (a : Buffer) (start j : ℕ) := a.get (start+(j+1))
def magnitude (a : Buffer) (start count : ℕ) := Digits.pack B count (digit a start)
def finish (s x q : ℕ) := if s = 0 then x else (q-x)%q
def residue (a : Buffer) (start count q : ℕ) :=
  finish (a.get start) (magnitude a start count%q) q

def accumulate (a : Buffer) (start q b x : ℕ) :=
  (x*B^b + magnitude a start b) % q

def step (a : Buffer) (start q b x : ℕ) := (x*B+digit a start b)%q

variable {a : Buffer} {start n q b x : ℕ}

theorem consume (a : Buffer) (start q b x : ℕ) :
    accumulate a start q b (step a start q b x) = accumulate a start q (b+1) x := by
  rw [accumulate,accumulate,step,magnitude,magnitude,Digits.pack,Digits.pack,Finset.sum_range_succ,
    ← Nat.mod_add_mod,Nat.mod_mul_mod,Nat.mod_add_mod,pow_succ]
  congr 1;ring

theorem zero (hx : x < q) : accumulate a start q 0 x = x := by
  simp [accumulate,magnitude,Digits.pack,Nat.mod_eq_of_lt hx]

theorem begin_eq (a : Buffer) (start q n : ℕ) :
    accumulate a start q n 0 = magnitude a start n%q := by simp [accumulate]

theorem reduce (hw : a.width = 8) (hx : x < q) (pq : 0 < q) (lq : q ≤ B) :
    Wide.reduce (a.get (start+(b+1)),x) q = step a start q b x :=
  Wide.pair_eq (by simpa only [hw] using a.fits (start+(b+1))) (hx.trans_le lq) pq lq

theorem finish_lt (hx : x < q) (s : ℕ) : finish s x q < q := by
  unfold finish
  split
  · exact hx
  · exact Nat.mod_lt _ (Nat.zero_lt_of_lt hx)

theorem below (a : Buffer) (start n : ℕ) (pq : 0 < q) : residue a start n q < q :=
  finish_lt (Nat.mod_lt _ pq) _

theorem positive (zero : a.get start = 0) (n q : ℕ) :
    magnitude a start n%q = residue a start n q := by simp [residue,finish,zero]

theorem negative (nonzero : a.get start ≠ 0) (n : ℕ) (pq : 0 < q) (lq : q ≤ B) :
    negWord (magnitude a start n%q) (q%B) = residue a start n q := by
  rw [neg_eq (Nat.mod_lt _ pq) lq,residue,finish,ite_eq_right nonzero]


/-- Any pair of register layouts implementing this step has the same
closed-form result. The empty pass preserves the whole machine state. -/
theorem traverse {T : Type} {P : Machine T} {t : T} {M : Mem} {R W : Loc → Prop}
    {head : ℕ → ℕ → Thread} (pq : 0 < q)
    (run : ∀ k < n, ∀ y < q, Through P t R W M (head (k+1) y) M (head k (step a start q k y)))
    (hb : b ≤ n) (hx : x < q) :
    Through P t R W M (head b x) M (head 0 (accumulate a start q b x)) := by
  induction b generalizing x with
  | zero =>
    rw [zero hx]
    exact fun s h => ⟨s,Segment.refl,h⟩
  | succ b ih =>
    have bound : step a start q b x < q := Nat.mod_lt _ pq
    rw [← consume]
    exact (run b hb x hx).chain (ih (Nat.le_of_succ_le hb) bound)

end SigabaNeo.Lattices.GPU.Runtime.Multiword
