import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCells
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteAccepted

/-! # Storing accepted samples by population count -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 3800000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


namespace Round

def rawSlot (a : Round p) (i : ℕ) := (pop a.accept i+a.made)%2^32

def skip (a : Round p) (i : ℕ) :=
  taken (either (!a.accept i).toNat (geU 32 (a.rawSlot i) (p.need a.row)))

def stored (a : Round p) (u : p.Id) :=
  point 2619 ((2366,mask a.accept)::a.withFlag u)

theorem slot_eq (v : a.Valid) (hi : i < 32) : a.rawSlot i = a.slot i := by
  have := v.made
  have := p.need_lt a.row
  have := rank_le a.accept i
  rw [rawSlot,pop_eq _ hi.le,slot,Nat.add_comm,Nat.mod_eq_of_lt (by omega)]

theorem skip_eq (v : a.Valid) (hi : i < 32) :
    a.skip i = false ↔ a.accept i = true ∧ a.slot i < p.need a.row := by
  have := v.made
  have := p.need_lt a.row
  have := rank_le a.accept i
  have bound : a.slot i < 2^32 := by unfold slot; omega
  rw [skip,slot_eq v hi,geU_eq bound (by omega)]
  cases a.accept i <;> by_cases h : p.need a.row ≤ a.slot i <;>
    simp [h,IntOp.taken,either,AluOp.apply,bit]
  omega

def rawAddress (a : Round p) (i : ℕ) :=
  (p.draw+(((a.row*128+extend (a.rawSlot i))%2^64) <<< 3)%2^64)%2^64

theorem rawAddress_eq (f : Input p heap a.tape M) (v : a.Valid)
    (hi : i < 32) (ok : a.slot i < p.need a.row) :
    a.rawAddress i = p.draw+8*(a.row*128+a.slot i) := by
  have := f.regions.output.lt f.placed (by decide) (p.before ok).1
  have := (p.before ok).2
  rw [rawAddress,slot_eq v hi,extend_eq (by omega),Nat.shiftLeft_eq]
  omega

theorem store (f : Input p heap a.tape M) (v : a.Valid)
    (out : p.Filled N a.row a.made (a.put r)) (u : p.Id) :
    Moves (p.prog heap) u p.common (a.writes u) M N (a.ranked u) (a.stored u) := by
  have hi := lane_lt u
  cases test : a.skip (lane u) with
  | false =>
    obtain ⟨ok,lt⟩ := (skip_eq v hi).mp test
    have mem := out (a.slot (lane u)) (Nat.le_add_right ..) lt
    rw [a.saved hi ok] at mem
    have put := Plan.store f u (p.before lt).1 (rawAddress_eq f v hi lt) mem
    let w := Plan.cell (a.row*128+a.slot (lane u))
    have eq (l : Loc) : w l ∨ blank l ↔ a.writes u l :=
      ⟨fun h => ⟨ok,lt,h.elim id False.elim⟩,fun h => .inl h.2.2⟩
    refine moves (C:=white_kernel.body)
      (path:=.read (.block 5 [] (.branch false (.block 4 [] .stop))) (.send w false .stop))
      rfl eq ?_
    exact path%[5,congrArg some test,4,rfl,put,True.intro,rfl,kept% 31]
  | true =>
    have eq (l : Loc) : blank l ↔ a.writes u l := by
      refine ⟨False.elim,fun h => ?_⟩
      have e := (skip_eq v hi).mpr ⟨h.1,h.2.1⟩
      simp [test] at e
    refine moves (C:=white_kernel.body)
      (path:=.read (.block 5 [] (.branch true .stop)) .stop) rfl eq ?_
    exact path%[5,congrArg some test,rfl,rfl,kept% 31]

end Round


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
