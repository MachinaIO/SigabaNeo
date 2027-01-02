import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFetch

/-! # Computing the tie predicate and collecting the first vote -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 3500000


def tie : Ballot.Site := ⟨205,195,196,197⟩
def acceptVote : Ballot.Site := ⟨2607,2364,2365,2366⟩

namespace Round
variable {p : Plan} {heap : List Alloc} {M N : Mem} {s z : Thread}
  {u : p.Id} {a : Round p}

def candidate (a : Round p) (u : p.Id) : Bindings :=
  let o := a.offer (lane u)
  [(85,Screen.code (a.quick (lane u))),(86,o.b),(87,o.value),(88,o.top.val)]

def flags (a : Round p) (u : p.Id) : Bindings :=
  (195,(a.ties (lane u)).toNat)::(196,4294967295)::a.candidate u

def tentative (a : Round p) (u : p.Id) := point 205 (a.flags u ++ a.regs u)
def voted (a : Round p) (u : p.Id) :=
  point 206 ((197,mask a.ties)::(a.candidate u ++ a.regs u))

theorem code_eq (o : Option Bool) :
    AluOp.apply (.setp .eq 32 true) [Screen.code o,2] = o.isNone.toNat := by
  rcases o with _|(_|_) <;> rfl

theorem signal (a : Round p) (u : p.Id) :
    Preserves (p.prog heap) u 195 blank blank M N (point 203 (a.candidate u))
      (point 205 (a.flags u)) := by
  refine protectedPath (C:=white_kernel.body) (path:=.read (.block 2 [] .stop) .stop)
    rfl (fun _ => Iff.rfl) ?_
  intro saved
  exact path%[rfl,2,rfl,rfl,congrArg some (code_eq _),kept% 5]

theorem preview (h : p.s.Valid) (a : Round p) (u : p.Id) :
    Preserves (p.prog heap) u 80 blank blank M N
      (Candidate.whiteStart p.s.sigma (a.word (lane u)) (a.extra (lane u)))
      (point 205 (a.flags u)) := by
  have e : Preserves (p.prog heap) u 80 blank blank M N
      (Candidate.whiteStart p.s.sigma (a.word (lane u)) (a.extra (lane u)))
      (Screen.whiteResult p.exponent (Candidate.sample 0 (p.s.sigma/2)
        (a.word (lane u)) (a.extra (lane u)))) := by
    rw [p.sigma_eq]
    exact Screen.previewWhite rfl (by have := p.width h; omega) (a.tape _).isLt
  exact e.before ((signal a u).smaller (by decide))

theorem prepare (f : Input p heap a.tape M) (v : a.Valid) (u : p.Id) :
    Moves (p.prog heap) u p.common blank M N (a.top u) (a.tentative u) := by
  intro s live
  obtain ⟨x,load,h⟩ := fetch f v u (N:=N) _ live
  obtain ⟨y,step,hy,kept⟩ := preview f.valid a u (heap:=heap) (M:=M) (N:=N) x
    (h.cut rfl (kept% 6))
  have held : holds y (a.regs u) := h.save kept rfl (kept% 28)
  exact ⟨y,load.pureEnd step,hy.attach (kept% 6) held⟩

theorem tie_ready (h : Scalar.Live s (a.tentative u)) : tie.Ready a.ties (lane u) s :=
  ⟨h.safe,h.pc,h.reg _ _ rfl,h.reg _ _ rfl⟩

theorem tie_cast (h : Scalar.Live s (a.tentative u)) : Scalar.Live (tie.cast a.ties s) (a.voted u) := by
  have saved : Kept 197 s (tie.cast a.ties s) := by
    intro i hi x hx
    exact (Ballot.Site.cast_keep (v:=tie) a.ties s (show i ≠ 197 by omega)).trans hx
  obtain ⟨ok,pc,dst,_⟩ := (tie_ready h).cast
  exact (Scalar.Live.refl ok).cut pc ⟨dst,h.save saved rfl (kept% 32)⟩

end Round


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
