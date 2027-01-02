import SigabaNeoStd.Lattices.GPU.Runtime.MatrixArgs

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {p x y i n : ℕ}

/-! A signed term of a negacyclic convolution. A wrap in the source index
changes addition into subtraction. -/

def accumulate (p : ℕ) (negative : Bool) (x y : ℕ) :=
  if negative then (x+p-y)%p else (x+y)%p

theorem below (pos : 0 < p) (negative : Bool) (x y : ℕ) : accumulate p negative x y < p := by
  rw [accumulate];split <;> exact Nat.mod_lt _ pos

theorem addTerm (hx : x < p) (hy : y < p) (lim : p ≤ B) :
    sumWord y x (p%B) = accumulate p false x y := by
  rw [sum_eq hy hx lim,Nat.add_comm];rfl

def subtract (x y q : ℕ) :=
  plus (minus x y) (IntOp.choose q 0 (IntOp.ltU 64 x y))

theorem subTerm (hx : x < p) (hy : y < p) (lim : p ≤ B) :
    subtract x y (p%B) = accumulate p true x y := by
  change _ = (x+p-y)%p
  rw [← sub_eq hx hy lim,subtract,subWord,plus_eq,plus_eq,Nat.add_comm]

theorem advance (hn : n < B) (hi : i < n) :
    IntOp.taken (IntOp.ltU 64 (plus i 1) n) = decide (i+1 < n) := by
  have lim : i+1 < B := Nat.lt_of_le_of_lt hi hn
  rw [inc lim,IntOp.lt_branch lim hn]

theorem series {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M : Mem}
    (head : ℕ → Thread)
    (step : ∀ i, i < n → Through P t R W M (head i) M (head (i+1))) :
    Through P t R W M (head 0) M (head n) := by
  suffices ∀ k, k ≤ n → Through P t R W M (head 0) M (head k) from this n le_rfl
  intro k
  induction k with
  | zero => exact fun _ s live => ⟨s,Segment.refl,live⟩
  | succ k ih => exact fun h => (ih (by omega)).chain (step _ h)

theorem pairHigh (ptr : ℕ) : offset (plus ptr 72) 8 = offset ptr 80 := by
  simp only [offset_eq,plus_eq,base,Nat.mod_add_mod]

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul
