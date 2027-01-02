import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteModel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Warp64
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Linear
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ShapeFields

/-! # Warp layout, caller-owned arrays and bounds for the two tape cursors -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


namespace Plan

variable (p : Plan)

def descriptor : Launch SampleOp :=
  Launch.linear .white p.s.coords [p.s.packed,p.coins,p.draw] 64

abbrev blocks (p : Plan) := Lachesis.PTX.vol (Linear.dims p.s.coords)
abbrev Id (p : Plan) := Warp64.Id p.blocks
abbrev call (heap : List Alloc) := p.descriptor.native heap
abbrev prog (heap : List Alloc) : Machine p.Id := (p.call heap).prog white_kernel

theorem geometry (heap : List Alloc) : Geometry (p.prog heap) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

def status := Word.target 3 p.s.drawStatus 4 (.inl rfl)
def common (l : Loc) := Word.Param l ∨ bytes 4 0 (8*p.s.perturbWords) l
def cell (i : ℕ) := bytes 3 (8*i) 8
def remaining (k j : ℕ) (l : Loc) :=
  ∃ i, j ≤ i ∧ i < p.need k ∧ cell (k*128+i) l

structure Regions (heap : List Alloc) : Prop where
  tape : Region heap 4 0 8 p.s.perturbWords p.coins
  output : Region heap 3 0 8 p.s.coords p.draw
  status : Region heap 3 p.s.drawStatus 4 1 (p.draw+p.s.drawStatus)

theorem capacity (h : p.s.Valid) : p.s.coords ≤ p.blocks*256 ∧ p.blocks*256 < 2^64 :=
  Launch.linearGrid_covers h.coords_range

theorem fullIndex (h : p.s.Valid) (t : p.Id) : index t < 2^64 ∧ Warp64.row t*128 < 2^64 := by
  have hm : t.1.val < p.blocks := t.1.isLt
  have ht : t.2.val < 64 := t.2.isLt
  have a := p.capacity h
  unfold Warp64.row index
  omega

theorem need_lt (k : ℕ) : p.need k ≤ 128 := min_le_right ..

theorem active (k : ℕ) : k*128 < p.s.coords ↔ k < p.s.warps := by unfold warps; omega

theorem before {i k : ℕ} (hi : i < p.need k) :
    k*128+i < p.s.coords ∧ i < 128 := by unfold need at hi; omega

theorem base_lt {k : ℕ} (hk : k*128 < p.s.coords) :
    p.start k+p.s.warpWords ≤ p.s.whiteWords := by
  rw [start,whiteWords,Nat.mul_comm p.s.warps,← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ ((p.active k).mp hk)

theorem tape_lt (h : p.s.Valid) : p.s.whiteWords < 2^61 := by
  have hv := h.proposalTape
  unfold perturbWords at hv
  omega

theorem clear (i : ℕ) (hi : i < p.s.coords) : ∀ l, cell i l → ¬p.status.owns l := by
  rintro l ⟨j,hj,rfl⟩ a
  obtain ⟨b,hb,e⟩ := (Word.target_owns _).mp a
  have := (Loc.heap.inj e).2
  unfold drawStatus v at this
  omega

end Plan

namespace Round

variable {p : Plan} {a : Round p} {i : ℕ}

theorem Valid.pos (v : a.Valid) (hi : i < 32) :
    a.pos i < p.start a.row+p.reserve ∧
    (p.s.proposalWords = 2 → a.pos i+32 < p.start a.row+p.reserve) := by
  have := v.index
  unfold Round.pos Plan.reserve
  rcases p.pace with pace|pace <;> rw [pace] <;> omega

theorem Valid.suffix (v : a.Valid) (hi : i < 32) (tie : a.ties i = true)
    (h : a.spent ≤ p.s.sampling.whiteTies) : a.suffix i+3 ≤ p.s.whiteWords := by
  have le := p.base_lt v.active
  rw [p.rowSize] at le
  have := rank_lt_rank tie hi
  unfold spent at h
  unfold Round.suffix
  omega

theorem Valid.word (v : a.Valid) (hi : i < 32) :
    a.pos i < p.s.whiteWords ∧ (p.s.proposalWords = 2 → a.pos i+32 < p.s.whiteWords) := by
  have le := p.base_lt v.active
  rw [p.rowSize] at le
  have := v.pos hi
  omega

theorem Valid.count (v : a.Valid) : a.made ≤ a.count ∧ a.count ≤ 160 := by
  have := rank_le a.accept 32
  have := v.made
  have := p.need_lt a.row
  unfold Round.count slot
  omega

theorem Valid.spent (v : a.Valid) (h : p.s.Valid) : a.spent < 2^64 := by
  have := v.used
  have := p.ties h
  have := rank_le a.ties 32
  unfold Round.spent
  omega

theorem Valid.next (v : a.Valid) (room : a.spent ≤ p.s.sampling.whiteTies)
    (more : a.count < p.need a.row) (again : a.index+1 < p.s.sampling.whiteRounds) :
    a.next.Valid := ⟨v.active,again,room,more⟩

end Round

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
