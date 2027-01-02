import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetConfirm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Warp64
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TowerFields
import SigabaNeoStd.GPU.PTX.Block.PairStore

/-! # Octet geometry, residents and the strided online tape -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 32768
set_option maxHeartbeats 6600000


namespace Plan
variable (p : Plan)

def descriptor : Launch SampleOp :=
  Launch.grid1 .gadget ((p.s.n+7)/8)
    [p.s.packed,p.s.tower p.idx p.md,p.addr.draw,p.addr.target,p.addr.coins,
      p.addr.work p.s,p.addr.out] 64

abbrev blocks := Lachesis.PTX.vol ((p.s.n+7)/8,1,1)
abbrev Id (p : Plan) := Warp64.Id p.blocks
abbrev call (heap : List Alloc) := p.descriptor.native heap
abbrev prog (heap : List Alloc) : Machine p.Id := (p.call heap).prog gadget_kernel

def status := Word.target 6 p.s.outStatus 4 (.inl rfl)
def common (l : Loc) := Word.Param l ∨ bytes 3 0 p.s.drawBytes l ∨
  (∃ i, l = .heap 4 i) ∨ (∃ i, l = .heap 8 i)
def column (k j : ℕ) := bytes 6 (8*p.index k j) 8
def right (b : ℕ) := p.s.drawBytes+p.s.right b
def residue (k j b : ℕ) := bytes 3 (p.right b+4*p.cell k j) 4

structure Regions (heap : List Alloc) : Prop where
  target : Region heap 8 0 8 (p.s.count*p.s.n) p.addr.target
  proposal : Region heap 3 0 8 p.s.coords p.addr.draw
  ap : Region heap 3 p.s.ap 8 (p.s.count*p.s.n) (p.addr.draw+p.s.ap)
  drawFlag : Region heap 3 p.s.drawStatus 4 1 (p.addr.draw+p.s.drawStatus)
  tape : Region heap 4 0 8 p.s.onlineWords p.addr.coins
  work : ∀ b < p.s.corrections, Region heap 3 (p.right b) 4 p.s.cells (p.addr.work p.s+p.s.right b)
  output : Region heap 6 0 8 p.s.coords p.addr.out
  status : Region heap 6 p.s.outStatus 4 1 (p.addr.out+p.s.outStatus)

theorem ordinary : Ordinary gadget_kernel := ⟨fun _ => rfl,rfl,rfl⟩

def coeff {p : Plan} (t : p.Id) := Warp64.index t/8
def lane {p : Plan} (t : p.Id) := t.2.val%8
def members {p : Plan} (k : ℕ) (t : p.Id) := coeff t = k

abbrev scratch {p : Plan} (t : p.Id) := Resolve.scratch .gadget t
def readLane {p : Plan} (t : p.Id) (l : Loc) := p.common l ∨ scratch t l

variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


theorem capacity (h : p.Valid) : p.s.n ≤ p.blocks*8 ∧ p.blocks*64 < 2^32 := by
  have := h.shape.n_le
  simp only [blocks,Lachesis.PTX.vol,mul_one]
  omega

theorem index_lt (h : p.Valid) (t : p.Id) : Warp64.index t < 2^32 := by
  have := (capacity h).2
  unfold Warp64.index
  omega

theorem coeff_lt (t : p.Id) : coeff t < p.blocks*8 := by
  unfold coeff Warp64.index
  omega

theorem lane_lt (t : p.Id) : lane t < 8 := Nat.mod_lt _ (by decide)

theorem lane_eq (h : members k u) :
    u.1.val = k/8 ∧ u.2.val = k%8*8+lane u := by
  unfold members coeff Warp64.index at h
  unfold lane;omega

theorem lane_at (heap : List Alloc) (h : members k u) :
    ((p.prog heap).env u).lane.val = (octet k).val*8+lane u := by
  obtain ⟨_,a⟩ := lane_eq h
  change u.2.val%32 = k%4*8+lane u
  unfold lane at a ⊢;omega

theorem getLane (hk : k < p.blocks*8) (hi : i < 8) :
    ∃ t : p.Id, members k t ∧ lane t = i := by
  refine ⟨(⟨k/8,by omega⟩,⟨k%8*8+i,by omega⟩),?_,?_⟩
  · change (k/8*64+(k%8*8+i))/8 = k;omega
  · change (k%8*8+i)%8 = i;omega

theorem unique (a : members k u) (b : members k v) (e : lane u = lane v) : u = v := by
  obtain ⟨x,y⟩ := lane_eq a
  obtain ⟨m,n⟩ := lane_eq b
  exact Prod.ext (Fin.ext (x.trans m.symm)) (Fin.ext (by rw [y,n,e]))

theorem cover (hk : k < p.blocks*8) (heap : List Alloc) :
    Cover (p.prog heap) (members k) .octet := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨t,h,_⟩ := getLane hk (by decide : 0 < 8)
    exact ⟨t,h⟩
  · intro t ht v
    change (v.1.val = t.1.val ∧ (Block.Scope.exchange .octet = Block.Scope.cta ∨
      v.2.val/8 = t.2.val/8)) ↔ members k v
    simp only [reduceCtorEq,false_or]
    unfold members coeff Warp64.index at ht ⊢
    omega
  · intro t ht j hj
    have hq : j.val/8 = k%4 := by
      change j.val/8 = t.2.val%32/8 at hj
      unfold members coeff Warp64.index at ht
      omega
    obtain ⟨v,hv,eq⟩ := getLane hk (Nat.mod_lt j.val (by decide : 0 < 8))
    refine ⟨v,hv,Fin.ext ?_⟩
    rw [lane_at heap hv,eq]
    unfold octet
    dsimp;omega

theorem Valid.first_fits (h : p.Valid) : p.first+p.digits ≤ p.s.width := by
  have := Nat.mul_le_mul_right p.s.digits h.index
  rw [Nat.succ_mul] at this
  exact this

theorem Valid.slot_lt (h : p.Valid) (hk : k < p.s.n) : p.slot k < p.s.count*p.s.n := by
  have := Nat.mul_le_mul_right p.s.n h.index
  rw [Nat.succ_mul] at this
  unfold slot;omega

theorem Valid.tile (h : p.Valid) (hk : k < p.s.n) (hj : j < p.digits) :
    p.cell k j < p.s.cells ∧ p.index k j < p.s.coords := by
  have w := h.first_fits
  have e : p.first+j+1 ≤ p.s.width := by omega
  have f := Nat.mul_le_mul_right p.s.n e
  have g := Nat.mul_le_mul_right p.s.n (Nat.add_le_add_left e p.s.m)
  rw [Nat.succ_mul] at f
  rw [← Nat.add_assoc,Nat.succ_mul] at g
  unfold cell Plan.index coords cells dim
  omega

theorem Valid.tape_lt (h : p.Valid) (hk : k < p.s.n) (hj : j < p.limit) :
    p.localWord k j < p.s.onlineWords := by
  have vi := Nat.mul_le_mul_right p.limit h.index
  rw [Nat.succ_mul] at vi
  have l := Nat.mul_le_mul_right p.s.n
    (show p.idx*p.limit+j+1 ≤ p.s.count*p.limit by omega)
  rw [Nat.succ_mul,Nat.add_mul] at l
  change _ < p.s.n*p.s.count*p.limit
  rw [Nat.mul_assoc, Nat.mul_comm p.s.n]
  unfold localWord start
  omega

theorem tape_bound (h : p.Valid) : p.s.onlineWords < 2^61 := by
  have := h.shape.gadgetTape;omega
end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
