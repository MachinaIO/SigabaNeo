import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteStart

/-! # Entering the proposal loop with the two runtime budgets -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64

set_option maxRecDepth 24576
set_option maxHeartbeats 6300000


namespace Round
variable {p : Plan}

def fixed (p : Plan) (k : ℕ) (u : p.Id) : Bindings :=
  (32,k*128)::(39,p.s.sampling.whiteRounds)::(42,p.need k)::(44,p.s.proposalWords)::
  (52,p.start k)::(55,2^lane u-1)::(57,p.s.proposalWords)::(59,p.start k+lane u)::
  (60,p.s.sigma)::(61,p.s.sigma/2)::(62,Double.PTX.cvt 64 p.s.sigma)::
  (63,Candidate.mask (p.s.sigma/2))::(64,p.s.sampling.whiteTies)::(66,p.reserve)::
  (67,0)::(68,1)::(10,p.draw)::(11,p.coins)::Plan.hardware u

def regs (a : Round p) (u : p.Id) : Bindings :=
  (69,a.index)::(70,a.used)::(47,a.made)::fixed p a.row u

def top (a : Round p) (u : p.Id) := point 66 (a.regs u)

end Round

namespace Plan
variable {p : Plan} {heap : List Alloc} {k : ℕ} {R W : WriteSet} {u : p.Id}

theorem enter (h : p.s.Valid) (hu : members k u) (act : k*128 < p.s.coords)
    (a : Parameters p ((p.prog heap).env u) (p.prog heap).init)
    (allow : ∀ l, Word.Param l → R l) (tape : WordTape) :
    let P := p.prog heap
    Through P u R W P.init (p.header k u) P.init ((p.initial tape k).top u) := by
  have go := (branch h hu).trans (decide_eq_false (not_le.mpr act))
  have r := narrow_eq (p.rounds h)
  have g := (congrArg (fun x => eq32 x 0) r).trans
    ((eq32_iff (p.rounds h) (by decide)).trans (decide_eq_false h.sampling.whiteRounds.ne'))
  have pe := extend_eq p.pace_lt
  have pn := (congrArg narrow pe).trans (narrow_eq p.pace_lt)
  have start := start_eq h act
  have l := lane_lt u
  have ext := extend_eq (show lane u < 2^32 by omega)
  have first := (congrArg₂ (fun x y => (x+y)%2^64) start ext).trans
    (Nat.mod_eq_of_lt (by have := start_lt h act; omega))
  have half := Cutoff.shr_apply (p.sigma_lt h) (show 1 ≤ 64 by decide)
  have mask := congrArg Candidate.mask half
  refine through (C:=white_kernel.body)
    (path:=.branch false (.block 17 [.load p.s.proposalWords,
        .vector [p.s.sampling.whiteRounds,p.s.sampling.whiteTies]]
      (.branch false (.block 15 [.load p.s.sigma,.load p.s.sampling.whiteTies] .stop)))) rfl ?_
  exact path%[congrArg some go,4,Word.load_param a.pace allow [],1,rfl,
    Word.vector_param a.limits allow [],10,congrArg some g,3,
    Word.load_param a.sigma allow [],1,⟨rfl,width_defined h⟩,1,
    Word.load_param a.ties allow [],7,rfl,rfl,rfl,rfl,rfl,
    rfl,congrArg some r,congrArg some (need_eq h act),congrArg some pe,
    congrArg some start,congrArg some (ballot_eq l),congrArg some pn,congrArg some first,
    rfl,congrArg some half,rfl,congrArg some mask,rfl,congrArg some (reserve_eq' h),kept% 11]

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
