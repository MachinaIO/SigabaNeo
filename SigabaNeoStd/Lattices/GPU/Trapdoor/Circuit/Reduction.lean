import SigabaNeoStd.Circuit.IntegerWire
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ShuffleAdd

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Reduce
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled

variable {C : Context}

abbrev Lanes (C : Context) := ℕ → IntWire C

def reads (v : Lanes C) (r : C.Input) := fun i ↦ (v i).read r

def lo (z : IntWire C) := z.unsigned 64
def hi (z : IntWire C) := (z.div (2^64)).unsigned 64

@[simp] theorem lo_eq (z : IntWire C) (r : C.Input) :
    (lo z).read r = Sum.lo (z.read r) := IntWire.read_unsigned ..

@[simp] theorem hi_eq (z : IntWire C) (r : C.Input) :
    (hi z).read r = Sum.hi (z.read r) := by
  rw [hi,IntWire.read_unsigned,IntWire.read_div,Int.natCast_pow,Int.cast_ofNat_Int]; rfl

/-- The shuffle moves exactly two 64-bit halves. A signed 128-bit slice
handles overflow on arbitrary malformed input as well. Narrow lanes,
including public padding, already fit and need only wires. -/
def transfer (z : IntWire C) :=
  if z.data.width ≤ 127 ∧ z.bias ≤ 2^127 then z
  else IntWire.signed 128 (z.unsigned 128)

@[simp] theorem transfer_eq (z : IntWire C) (r : C.Input) :
    (transfer z).read r = Reduction.transfer (z.read r) := by
  rw [transfer,Reduction.transfer]
  split
  · rename_i h
    have := (z.data.bound r).trans_le (Nat.pow_le_pow_right (by decide) h.1)
    rw [IntWire.read,Int.bmod_def]
    split <;> omega
  · rw [IntWire.read_signed,IntWire.read_unsigned,Int.bmod_def]
    split_ifs <;> omega

def warp : ℕ → Lanes C → Lanes C
  | 0, x => x
  | n+1, x => warp n fun i ↦
      (x i).add (transfer (x (Lachesis.shflSrc .down i (2^n) 31).1))

theorem warp_eq (n : ℕ) (v : Lanes C) (r : C.Input) :
    reads (warp n v) r = Reduction.warp n (reads v r) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [warp,ih,Reduction.warp]
    congr 1
    funext i
    simp only [reads,IntWire.read_add,transfer_eq,Reduction.next]

def totals (x : Lanes C) (t : ℕ) :=
  if t < 8 then warp 5 (fun i ↦ x (t*32+i)) 0 else IntWire.const 0

def sum (x : Lanes C) := warp 3 (totals x) 0

theorem sum_eq (x : Lanes C) (r : C.Input) :
    (sum x).read r = Reduction.block (reads x r) := by
  have e : reads (totals x) r = Reduction.totals (reads x r) := by
    funext t
    unfold reads totals Reduction.totals
    split
    · exact congrFun (warp_eq 5 (fun i ↦ x (t*32+i)) r) 0
    · exact IntWire.read_const ..
  rw [Reduction.block,← e]
  exact congrFun (warp_eq 3 (totals x) r) 0

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Reduce
