import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteSolve

/-! # Collecting the acceptance vote after resolving every tie -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 3400000


namespace Round
open Choice (FiniteLane)
variable {p : Plan} {heap : List Alloc} {M N : Mem} {s z : Thread}
  {u : p.Id} {a : Round p}

def accepted (a : Round p) (u : p.Id) :=
  point 2607 ((2363,(!a.accept (lane u)).toNat)::(2364,(a.accept (lane u)).toNat)::
    (2365,4294967295)::a.withFlag u)

def ranked (a : Round p) (u : p.Id) :=
  point 2608 ((2366,mask a.accept)::(2363,(!a.accept (lane u)).toNat)::a.withFlag u)

theorem accept_flag (b : Bool) :
    AluOp.apply (.setp .eq 16 true) [b.toNat,0] = (!b).toNat ∧
    AluOp.apply (.setp .ne 16 true) [b.toNat,0] = b.toNat := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem signal_accept (a : Round p) (u : p.Id) :
    Moves (p.prog heap) u blank blank M N (a.solved u) (a.accepted u) := by
  obtain ⟨x,y⟩ := accept_flag (a.accept (lane u))
  refine moves (C:=white_kernel.body) (path:=.read (.block 3 [] .stop) .stop)
    rfl (fun _ => Iff.rfl) ?_
  exact path%[3,rfl,rfl,congrArg some x,congrArg some y,kept% 31]

theorem accept_ready (h : Scalar.Live s (a.accepted u)) :
    acceptVote.Ready a.accept (lane u) s := ⟨h.safe,h.pc,h.reg _ _ rfl,h.reg _ _ rfl⟩

theorem accept_cast (h : Scalar.Live s (a.accepted u)) :
    Scalar.Live (acceptVote.cast a.accept s) (a.ranked u) := by
  have saved : Kept 2366 s (acceptVote.cast a.accept s) := by
    intro i hi x hx
    exact (Ballot.Site.cast_keep (v:=acceptVote) a.accept s (show i ≠ 2366 by omega)).trans hx
  obtain ⟨ok,pc,dst,_⟩ := (accept_ready h).cast
  exact (Scalar.Live.refl ok).cut pc ⟨dst,h.save saved rfl (kept% 31)⟩

theorem second (f : Input p heap a.tape M) (v : a.Valid) (room : a.spent ≤ p.s.sampling.whiteTies)
    (u : p.Id) : ∃ N : Mem, ∀ s, Scalar.Live s (a.voted u) →
    FiniteLane (p.prog heap) u (inputLane u) M N s
      (fun z => Scalar.Live z (a.accepted u)) (localFrame u) := by
  obtain ⟨N,run⟩ := solution f v room u
  refine ⟨N,fun s hs => ?_⟩
  have pre := run _ hs
  classical
  let V : Mem := fun l => if localFrame u l then N l else M l
  have miss (l : Loc) (hl : ¬localFrame u l) : M l = V l := by simp [V,hl]
  have eq (l : Loc) (hl : localFrame u l) : N l = V l := by simp [V,hl]
  have first := pre.change eq
  have post (z : Thread) (hz : Scalar.Live z (a.solved u)) :
      FiniteLane (p.prog heap) u (inputLane u) V V z
        (fun y => Scalar.Live y (a.accepted u)) blank := by
    obtain ⟨y,l,hy⟩ := signal_accept a u (heap:=heap) (M:=V) (N:=V) _ hz
    exact .plain (l.read (fun _ e => e.elim)) hy
  exact (((first.bind post (fun _ _ => miss _) (fun _ _ _ => rfl)).cast
    (U:=localFrame u) (fun _ => ⟨fun x => x.elim id False.elim,Or.inl⟩)).change
    (fun l h => (eq l h).symm))

end Round


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
