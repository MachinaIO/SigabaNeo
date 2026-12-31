import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideRemainder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideStream
import SigabaNeoStd.GPU.PTX.Block.View
import SigabaNeoStd.GPU.PTX.Block.Eval

/-!
# Registers of a quotient digit, including the PTX carry between operations
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- A zero-extended subtraction with the carry convention of `sub.cc`. -/
def subtractWord (x y : UInt64) : UInt64 × UInt64 :=
  (low32 (low32 x - low32 y), if (low32 y).toNat ≤ (low32 x).toNat then 1 else 0)

/-- `subc.cc` consumes the complement of the carry. -/
def subtractNext (x y cc : UInt64) : UInt64 × UInt64 :=
  let r := low32 y + (1-cc)
  (low32 (low32 x - r), if r.toNat ≤ (low32 x).toNat then 1 else 0)

def addWord (x y : UInt64) : UInt64 × UInt64 :=
  let r := low32 x + low32 y
  (low32 r, if 2^32 ≤ r.toNat then 1 else 0)

def addNext (x y cc : UInt64) : UInt64 × UInt64 :=
  let r := low32 x + (low32 y + cc)
  (low32 r, if 2^32 ≤ r.toNat then 1 else 0)

def estimate (d k a b c : UInt64) : UInt64 :=
  let t := subtractWord c 0
  let u := subtractNext b d t.2
  let v := subtractNext a 4294967294 u.2
  let g := low32 (high32 a k + v.1)
  let test : UInt64 := if g.toNat % 2^32 < a.toNat % 2^32 then 1 else 0
  if test = 0 then g else 4294967295

/-- The first two multiply-adds include the zero word below the divisor. -/
def products (q d : UInt64) : UInt64 × UInt64 × UInt64 :=
  let x := addWord (low32 (q * 0)) 0
  let y := addNext (high32 q 0) 0 x.2
  let a := addWord (low32 (q * d)) y.1
  let b := addNext (high32 q d) 0 a.2
  (x.1,a.1,b.1)

/-- Three words of the partial remainder and the non-borrow bit. -/
structure Diff where
  next : UInt64
  lower : UInt64
  upper : UInt64
  ok : UInt64

def difference (a b c bottom lower upper : UInt64) : Diff :=
  let x := subtractWord c bottom
  let y := subtractNext b lower x.2
  let z := subtractNext a upper y.2
  ⟨x.1,y.1,z.1,(addNext 0 0 z.2).1⟩

def restore (d c lower upper : UInt64) : Diff :=
  let x := addWord c 0
  let y := addNext lower d x.2
  let z := addNext upper 0 y.2
  ⟨x.1,y.1,z.1,(addNext 0 0 z.2).1⟩

def decrement (q : UInt64) := low32 (q + 4294967295)

def words (x d q c : ℕ) : Diff :=
  ⟨u c,u (lo x d q),u (hi x d q),u (flag x d q)⟩

def nonzero (x : UInt64) : UInt64 := if x.toNat % 2^32 = 0 then 0 else 1

/-- Shift the remainder into position and test the last correction branch.
The two low divisor words are both zero. -/
def shiftWords (f e c r : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let w := subtractWord f 0
  let x := subtractNext e 0 w.2
  let y := subtractNext c 0 x.2
  let z := subtractNext r 0 y.2
  let t := subtractNext 0 0 z.2
  let v := subtractNext 0 0 t.2
  (w.1,x.1,y.1,z.1,if v.1.toNat % 2^32 = 4294967295 then 0 else 1)

variable {x q : ℕ}

theorem word_val (h : x < 2^32) : (u x).toNat = x :=
  toNat_ofNat_lt (h.trans (by decide))

theorem drop_word (h : x < 2^32) : low32 (u x) = u x := low32_ofNat h

theorem mul_word (h : x < 2^32) (hy : q < 2^32) :
    low32 (u x * u q) = u (x * q % 2^32) := by
  change low32 (UInt64.ofNat x * UInt64.ofNat q) = _
  rw [← UInt64.ofNat_mul, low32, toNat_ofNat_lt (mul_lt h hy)]

theorem high_word (h : x < 2^32) (hy : q < 2^32) :
    high32 (u x) (u q) = u (x * q / 2^32) := by
  rw [high32,word_val h,word_val hy,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt hy]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
