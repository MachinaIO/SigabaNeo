import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDistance

/-! # From bounded prefix reads to the vote of a single lane -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 65536
set_option maxHeartbeats 8700000


namespace Draw
variable {p : Plan} {a : Draw p} {pos i k j x y : ℕ} {M N : Mem}
  {R W : WriteSet} {s z : Thread} {T : Type} {P : Machine T} {t : T}


def ballotSite : Ballot.Site := ⟨817,698,262,699⟩

theorem ballot_code : ballotSite.Code gadget_kernel.body := rfl

theorem Valid.propose (h : a.Valid) (u : Screen.At .gadget P t) (pos i : ℕ) :
    Moves P t blank blank M N (a.words pos i (a.first pos i) (a.extra pos i))
      (a.candidate pos i) := by
  intro s hs
  obtain ⟨v,path,live,kept⟩ := Candidate.gadget (c:=a.floor) (e:=a.extra pos i)
    (M:=M) (N:=N) u h.state.half_lt (a.first_lt pos i) s (hs.cut rfl (kept% 6))
  have regs : holds v (a.loopRegs pos i) := hs.save kept rfl (kept% 55)
  exact ⟨v,path,(Live.refl live.safe).cut live.pc ⟨live.reg _ _ rfl,live.reg _ _ rfl,live.reg _ _ rfl,regs⟩⟩

theorem Valid.filtered (h : a.Valid) (u : Screen.At .gadget P t) (pos i : ℕ) :
    Moves P t blank blank M N (a.comparePoint pos i) (a.compared pos i) := by
  intro s hs
  have width : p.s.logG < 64 := by have := h.state.plan.shape.exponent_bound;omega
  obtain ⟨v,path,live,kept⟩ := Screen.previewGadget (M:=M) (N:=N)
    (o:=a.offer pos i) u width (a.distance_lt pos i) h.state.left_range h.state.right_range
    (a.bucket_le pos i) s (hs.cut rfl (kept% 9))
  have regs : holds v (a.prepared pos i) := hs.save kept rfl (kept% 61)
  exact ⟨v,path,(Live.refl live.safe).cut live.pc ⟨live.reg _ _ rfl,regs⟩⟩

private theorem vote_eq (o : Option Bool) :
    AluOp.apply (.setp .ne 32 true) [Screen.code o,0] =
      (decide (o ≠ some false)).toNat := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

theorem signal (u : Screen.At .gadget P t) (a : Draw p) (pos i : ℕ) :
    Through P t blank blank M (a.compared pos i) M (a.voting pos i) := by
  refine through (path:=.block 1 [] .stop) u ?_
  exact path%[1,rfl,rfl,congrArg some (vote_eq (a.quick pos i)),kept% 62]

theorem Valid.prepare (h : a.Valid) (u : Screen.At .gadget P t) (pos i : ℕ) :
    Moves P t blank blank M N (a.words pos i (a.first pos i) (a.extra pos i))
      (a.voting pos i) := by
  intro s live
  obtain ⟨v,q,hv⟩ := ((h.propose (M:=M) (N:=N) u pos i).after (h.difference u pos i)) s live
  obtain ⟨z,r,hz⟩ := ((h.filtered (M:=M) (N:=N) u pos i).after (signal u a pos i)) v hv
  exact ⟨z,q.pureEnd r,hz⟩

theorem ready (h : Live s (a.voting pos i)) :
    ballotSite.Ready (a.vote pos) (octet a.state.row) i s :=
  ⟨h.safe,h.pc,h.reg _ _ rfl,h.reg _ _ rfl⟩
end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
