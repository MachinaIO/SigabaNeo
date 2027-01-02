import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteWrite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteStatus

/-! # Completing, repeating or exhausting the ballot loop -/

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

def rawCount (a : Round p) :=
  (AluOp.apply (.popc 32) [mask a.accept]+a.made)%2^32

def post (a : Round p) (u : p.Id) :=
  if p.need a.row ≤ a.count then Plan.exitPoint
  else if a.index+1 < p.s.sampling.whiteRounds then a.next.top u
  else clearStart p a.row a.count u

theorem count_eq (v : a.Valid) : a.rawCount = a.count := by
  have := v.count
  rw [rawCount,show AluOp.apply (.popc 32) [mask a.accept] = rank a.accept 32 from total _,
    Nat.add_comm]
  exact Nat.mod_eq_of_lt (show a.count < 2^32 by omega)

theorem carry (h : p.s.Valid) (v : a.Valid) (u : p.Id) :
    Moves (p.prog heap) u blank blank M N (a.stored u) (a.post u) := by
  have hr := p.rounds h
  have hv := v.index
  have := v.count
  have := p.need_lt a.row
  have add : (a.index+1)%2^32 = a.index+1 := Nat.mod_eq_of_lt (by omega)
  have g : IntOp.taken (geU 32 a.rawCount (p.need a.row)) = decide (p.need a.row ≤ a.count) := by
    rw [count_eq v,geU_eq (by omega) (by omega),taken_bit]
  have t : IntOp.taken (ltU 32 ((a.index+1)%2^32) p.s.sampling.whiteRounds) =
      decide (a.index+1 < p.s.sampling.whiteRounds) := by
    rw [add,lt_branch (by omega) hr]
  unfold post
  split
  · rename_i full
    have yes := g.trans (decide_eq_true full)
    refine moves (C:=white_kernel.body)
      (path:=.read (.block 4 [] (.branch true .stop)) .stop) rfl (fun _ => Iff.rfl) ?_
    exact path%[4,congrArg some yes,rfl,rfl,True.intro]
  · rename_i more
    have no := g.trans (decide_eq_false more)
    split
    · rename_i ok
      have yes := t.trans (decide_eq_true ok)
      refine moves (C:=white_kernel.body) (path:=.read
        (.block 4 [] (.branch false (.block 2 [] (.branch true .stop)))) .stop)
        rfl (fun _ => Iff.rfl) ?_
      exact path%[4,congrArg some no,2,congrArg some yes,rfl,rfl,
        congrArg some add,rfl,congrArg some (count_eq v),kept% 25]
    · rename_i last
      have done := t.trans (decide_eq_false last)
      refine moves (C:=white_kernel.body) (path:=.read
        (.block 4 [] (.branch false (.block 2 [] (.branch false .stop)))) .stop)
        rfl (fun _ => Iff.rfl) ?_
      exact path%[4,congrArg some no,2,congrArg some done,rfl,rfl,
        congrArg some (count_eq v),kept% 9]

theorem emit (f : Input p heap a.tape M) (v : a.Valid)
    (out : p.Filled N a.row a.made (a.put r)) (u : p.Id) :
    Moves (p.prog heap) u p.common (a.writes u) M N (a.ranked u) (a.post u) := by
  intro s live
  obtain ⟨y,l,hy⟩ := store f v out u _ live
  obtain ⟨z,g,hz⟩ := carry f.valid v u (heap:=heap) (M:=M) (N:=N) _ hy
  exact ⟨z,l.pureEnd g,hz⟩

end Round


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
