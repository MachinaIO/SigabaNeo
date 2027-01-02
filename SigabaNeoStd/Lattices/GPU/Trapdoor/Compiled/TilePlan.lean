import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Ntt
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNttForward
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNttInverse
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Tile.Run
import SigabaNeoStd.GPU.PTX.Block.Flexible
import SigabaNeoStd.GPU.PTX.Block.SharedArray

/-! # A single shared-memory tile per polynomial -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000


namespace Plan
abbrev m (b : Plan) := b.n/4*1*1
abbrev Lane (b : Plan) := Fin b.m
abbrev Tiles (b : Plan) := b.Index × b.Lane

def blocked (b : Plan) (κ : Bool) : Launch Shared :=
  ⟨if κ then .inverse else .forward,(1,b.rows,b.limbs.length),(b.n/4,1,1),
    [b.packed,1,b.n,b.n,b.offset,0],8*b.n⟩

def kernel (κ : Bool) := if κ then ntt_inverse_kernel else ntt_forward_kernel
abbrev native (b : Plan) (κ : Bool) (heap : List Alloc) := (b.blocked κ).native heap
abbrev fast (b : Plan) (κ : Bool) (heap : List Alloc) : Machine b.Tiles :=
  (b.native κ heap).prog (kernel κ)

structure Tiled (b : Plan) (κ : Bool) : Prop extends b.Valid where
  four : b.w = 4
  lo : 128 ≤ b.n
  hi : b.n ≤ 4096
  inv : b.inv = κ

namespace Tiled
variable {b : Plan} {κ : Bool}

theorem low (h : b.Tiled κ) : 7 ≤ b.n.log2 := by
  have : ¬b.n.log2 < 7 := mt (Nat.log2_lt h.pos.ne').mp (by have := h.lo; omega)
  omega

theorem high (h : b.Tiled κ) : b.n.log2 ≤ 12 :=
  Nat.le_of_lt_succ ((Nat.log2_lt h.pos.ne').mpr (by have := h.hi; omega))

theorem exact (h : b.Tiled κ) : 4*b.m = b.n := by
  have e := h.low
  have fac : 4 ∣ b.n := by
    nth_rw 1 [h.powers]
    exact pow_dvd_pow 2 (show 2 ≤ b.n.log2 by omega)
  simpa only [m,Nat.mul_one] using Nat.mul_div_cancel' fac

theorem m32 (h : b.Tiled κ) : 32 ≤ b.m := by
  have := h.lo
  have := h.exact
  omega

theorem multiple (h : b.Tiled κ) : 32 ∣ b.m := by
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)
  rw [h.exact]
  nth_rw 1 [h.powers]
  exact pow_dvd_pow 2 (show 7 ≤ b.n.log2 from h.low)

theorem sizeOf (h : b.Tiled κ) : b.m ≤ 1024 := by
  have := h.hi
  have := h.exact
  omega

theorem shapeOf (h : b.Tiled κ) (heap : List Alloc) : Flexible.Shape (b.fast κ heap) :=
  ⟨lt_of_lt_of_le (by decide) h.m32,fun _ => rfl,fun _ => rfl⟩

end Tiled
end Plan

namespace Blocked

structure Ready (κ : Bool) (b : Plan) (d : Job) (heap : List Alloc) (c : b.Index) : Prop where
  h : b.Tiled κ
  placed : Placed heap
  args : d.Layout b c heap
  free : d.Private b
  adm : (b.native κ heap).Admits (Plan.kernel κ)
  data : d.Data b (b.fast κ heap).init

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


theorem ordinary (κ : Bool) : Ordinary (Plan.kernel κ) := by
  cases κ <;> exact ⟨fun _ => rfl,rfl,rfl⟩

def name := (ntt_forward_kernel.vars 0).vars[6].name
def area (b : Plan) (c : ℕ) := SharedArray.region name c 4 (2*b.n)
def cell (c i : ℕ) := SharedArray.cell name c 4 i
def row (b : Plan) (c : ℕ) := SharedArray.region name c 4 b.n
def tables (b : Plan) (c : ℕ) (l : Loc) := ∃ i, b.n ≤ i ∧ i < 2*b.n ∧ cell c i l

theorem location (h : b.Tiled κ) (t : b.Tiles) (hi : i < 2*b.n) :
    SharedArray.Address ((b.fast κ heap).env t) name t.1 4 i (1024+4*i) := by
  have := h.hi
  exact PtxSym.Block.shared (d:=Plan.kernel κ) (ℓ:=b.native κ heap)
    (w:=4) (name:=name) (align:=16) (base:=1024) (size:=8*b.n) (i:=4*i) (by revert h; cases κ <;> intro h <;> rfl) rfl t.1 t.2
    (by omega) (by decide) (by decide) (by omega) (by omega)

theorem area_read {l : Loc} (x : area b k l) : ¬d.read b l := by
  obtain ⟨_,_,_,_,rfl⟩ := x
  rintro ((⟨_,_,h⟩|⟨_,_,_,_,h⟩)|⟨_,_,_,_,h⟩) <;> cases h

theorem area_dest {l : Loc} (x : area b k l) : ¬d.dest b l := by
  obtain ⟨_,_,_,_,rfl⟩ := x
  rintro ⟨_,_,_,_,h⟩
  cases h

theorem area_iff (l : Loc) : area b k l ↔ row b k l ∨ tables b k l := by
  constructor
  · rintro ⟨i,h,w⟩
    exact if a : i < b.n then .inl ⟨_,a,w⟩ else .inr ⟨_,by omega,h,w⟩
  · rintro (⟨i,h,w⟩|⟨i,h,g,w⟩) <;> exact ⟨i,by omega,w⟩

theorem disjoint {l : Loc} (a : row b k l) : ¬tables b k l := by
  obtain ⟨i,hi,x⟩ := a
  rintro ⟨j,hj,_,y⟩
  have := (SharedArray.sameCell x y).2
  omega

end Blocked

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
