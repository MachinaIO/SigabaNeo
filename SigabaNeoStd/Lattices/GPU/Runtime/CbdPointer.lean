import SigabaNeoStd.Lattices.GPU.Runtime.CbdArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Cbd
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3900000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {j k n : ℕ} {c : Cursor}

/-! In the 64-bit output path nvcc increments all three pointers in
place. They refer to exactly the same towers as the indexed 32-bit path. -/
open Mod64
def muBase (v : Input) (L : PtxHeapLayout 0 1) :=
  plus (plus L.paramsAddr (scaled v.s.limbs 3)) 80
def muPtr (v : Input) (L : PtxHeapLayout 0 1) (k : ℕ) :=
  plus (muBase v L) (low k 16)
def qPtr (param k : ℕ) := plus param (scaled k 3)

theorem muPtr_eq (v : Input) (L : PtxHeapLayout 0 1) (k : ℕ) :
    offset (muPtr v L k) 0 = inverseAddr L.paramsAddr v.s.limbs k := by
  simp only [muPtr,muBase,inverseAddr,offset_eq,plus_eq,scaled_eq (by decide : 1 ≤ 64),
    scaled_eq (by decide : 3 ≤ 64),low_eq,base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring

theorem qNext (param k : ℕ) : plus (qPtr param k) 8 = qPtr param (k+1) := by
  simp only [qPtr,plus_eq,scaled_eq (by decide : 3 ≤ 64),base,Nat.mod_add_mod,Nat.add_mod_mod]
  congr 1;ring

theorem muNext (v : Input) (L : PtxHeapLayout 0 1) (k : ℕ) :
    plus (muPtr v L k) 16 = muPtr v L (k+1) := by
  simp only [muPtr,plus_eq,low_eq,base,Nat.mod_add_mod,Nat.add_mod_mod]
  congr 1;ring

theorem ptrNext (v : Input) (L : PtxHeapLayout 0 1) (i k : ℕ) :
    plus (plus (L.outAddrs 0) (scaled (v.fmt.dst i k) 3)) (scaled v.s.degree 3) =
      plus (L.outAddrs 0) (scaled (v.fmt.dst i (k+1)) 3) := by
  simp only [Sample.Format.dst,Input.fmt,plus_eq,scaled_eq (by decide : 3 ≤ 64),
    base,Nat.mod_add_mod,Nat.add_mod_mod]
  congr 1;ring

def pointer (v : Input) (param i : ℕ) :=
  let row := minus (v.fmt.indexWord i) (DoubleWord.high i (inverse v.s.degree))
  plus param (scaled (minus (plus i (low v.s.degree row)) (cut i v.s.degree)) 3)

theorem firstPtr (h : Valid v) (hi : i < v.fmt.work) (L : PtxHeapLayout 0 1) :
    pointer v (L.outAddrs 0) i = plus (L.outAddrs 0) (scaled (v.fmt.dst i 0) 3) := by
  have b := Sample.Format.small (p:=v.fmt) h.shape hi
  have m := (Sample.Format.layout (p:=v.fmt) h.shape hi h.shape.limbs).trans
    (h.shape.bound.trans (by decide : 2^62 < B))
  change v.fmt.start i*v.s.degree+i%v.s.degree < B at m
  rw [pointer,Sample.Format.index_eq (p:=v.fmt) h.shape hi,
    shiftRow b h.shape.degree h.shape.small.2.2.1,Nat.mod_eq_of_lt m]
  rfl

theorem muBase_eq (v : Input) (L : PtxHeapLayout 0 1) : muBase v L = muPtr v L 0 := by
  rw [muPtr,plus_eq,low_eq,zero_mul,Nat.zero_mod,Nat.add_zero,
    Nat.mod_eq_of_lt (show muBase v L < B from plus_lt ..)]

theorem qBase_eq (d : Device v.call P L code) (t : v.call.Id) : L.paramsAddr = qPtr L.paramsAddr 0 := by
  have := (d.io t).ok.params_bounds.2.1
  rw [qPtr,plus_eq,scaled_eq (by decide),zero_mul,Nat.zero_mod,Nat.add_zero,
    Nat.mod_eq_of_lt (by unfold base;omega)]

end SigabaNeo.Lattices.GPU.Runtime.Cbd
