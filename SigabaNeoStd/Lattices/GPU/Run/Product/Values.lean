import SigabaNeoStd.Lattices.GPU.Run.Table

/-! The same array expressions are instantiated with u64 values for the
PTX proof and with NAND words for the subcircuits. -/
namespace SigabaNeo.Lattices.GPU.Product
open PtxSym

/-- Low word of the remainder after estimating the quotient with the
bits 50 to 113 of the 128-bit product, as compiled by nvcc. -/
def estimateRem (q r x y : UInt64) :=
  let lo := y*x
  let shifted := shrw 64 lo 50 ||| shl64 (hi64 y x) 14
  lo - hi64 shifted r * q

def mul (q r x y : UInt64) := correct q (correct q (estimateRem q r x y))

/-- One table of 49,168 u64 words per limb, shared by all components. -/
def slot (i : ℕ) := 49168 * (i / 8192)

def width (l : ℕ) := 8192*l

variable {α : Type*}

structure Ops (α : Type*) where
  zero : α
  add : α → α → α → α
  mul : α → α → α → α → α

def raw : Ops UInt64 := ⟨0, Matrix.add, mul⟩

/-- Accumulation for one of the two weight rows, in digit order. -/
def acc (o : Ops α) (n : ℕ) (a b : ℕ → α) (q r : α) (i base : ℕ) : ℕ → α
  | 0 => o.zero
  | k+1 => o.add q (o.mul q r (a (k*n+i)) (b ((base+k)*n+i))) (acc o n a b q r i base k)

/-- Two rows of slotwise dot products. -/
def paired (o : Ops α) (d n : ℕ) (a b tbl : ℕ → α) (j : ℕ) : α :=
  let i := j % n
  acc o n a b (tbl (slot i)) (tbl (slot i+1)) i (if j < n then 0 else d) d

end SigabaNeo.Lattices.GPU.Product
