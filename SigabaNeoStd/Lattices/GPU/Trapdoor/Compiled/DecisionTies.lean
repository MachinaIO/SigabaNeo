import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionCompare

/-! # The last refinement never requests another precision step -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 65536
set_option maxHeartbeats 12500000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


variable {y : ℕ} {F : Mem}

def precise (p : Plan) (d : Data) (x y : ℕ) :=
  if d.ticket < p.value x y .upper then some true
  else if p.s.sampling.refinements = p.round then some false
  else if d.ticket < p.value x y .lower then none else some false

def answer (p : Plan) (d : Data) (x y : ℕ) (o : Option Bool) :=
  match p.mode,o with
  | .refill,none => p.precise d x y
  | _,_ => o

theorem Fallback.across (fb : p.Fallback heap d x M) (a : Side) (v : ℕ) :
    p.Fallback heap d x (p.fill M a.slot 6 v) :=
  ⟨fb.1.fill _ _ _,fb.2.1.far (.inl (by cases a <;> decide)) _,
    fun e => (fb.2.2 e).far (.inl (by cases a <;> decide)) _⟩

theorem Link.exactStep (b : p.Link heap d) (e : p.mode = .refill)
    (a : Side) (fb : p.Fallback heap d x M)
    (rest : ∀ N, p.Fallback heap d x N →
      p.Post heap N F (p.compared x y a (decide (d.ticket < p.value x y a)))) :
    p.Post heap M F (p.callIn x y a) := by
  have next := fb.across a (p.value x y a)
  have cmp := b.checkTicket e a next (p.filled M a.slot 6 (p.value x y a))
  have done := (rest _ next).pre cmp (fun _ h => h.elim) (fun _ _ _ => rfl)
  exact (done.fill (keepCutoff e a heap M x y) (fun _ => id)
    (side_room e a)).choose (runCutoff e a heap M x y)

theorem Link.checkLimit (b : p.Link heap d) (e : p.mode = .refill)
    (h : p.Same heap M) (x y : ℕ) :
    Through (p.prog heap) lead Word.Param blank M (p.limitPoint x y) M
      (if p.s.sampling.refinements = p.round then p.endPoint y (some false)
        else p.callIn x y .lower) := by
  have hc := (p.device heap).code lead
  rw [e] at hc
  have args := h.args b
  have test : taken (bit (Cmp.eq.on 32 true p.s.sampling.refinements p.round)) =
      decide (p.s.sampling.refinements = p.round) := by
    rw [taken_bit]
    exact Bool.eq_iff_iff.mpr ((signed32 b.valid.shape.rounds_lt b.valid.round_lt).trans
      decide_eq_true_iff.symm)
  unfold limitPoint endPoint callIn across limitRegs lateRegs lowDigits contractWords
  rw [e]
  split
  next k =>
    rw [decide_eq_true k] at test
    refine through (path:=.block 4 [.load p.round,.load p.s.sampling.refinements]
      (.branch true .stop)) hc ?_
    exact path%[args.round,args.limit,2,congrArg some test,rfl,rfl,kept% 13]
  next k =>
    rw [decide_eq_false k] at test
    refine through (path:=.block 4 [.load p.round,.load p.s.sampling.refinements]
      (.branch false .stop)) hc ?_
    exact path%[args.round,args.limit,2,congrArg some test,rfl,rfl,kept% 24]

theorem Link.slow (b : p.Link heap d) (e : p.mode = .refill)
    (fb : p.Fallback heap d x M) (y : ℕ) :
    p.Post heap M (p.endImage d x y (p.prog heap).init (p.precise d x y))
      (p.callIn x y .upper) := by
  refine b.exactStep e .upper fb ?_
  intro N hn
  unfold precise
  split
  next yes =>
    rw [decide_eq_true yes]
    exact b.publish hn y (some true)
  next no =>
    rw [decide_eq_false no]
    refine Post.before ?_ (b.checkLimit e hn.1.same x y) p.param
    by_cases last : p.s.sampling.refinements = p.round
    · rw [ite_eq_left last,ite_eq_left last]
      exact b.publish hn y (some false)
    rw [ite_eq_right last,ite_eq_right last]
    refine b.exactStep e .lower hn ?_
    intro K hk
    split
    next more =>
      rw [decide_eq_true more]
      exact b.publish hk y none
    next retry =>
      rw [decide_eq_false retry]
      exact b.publish hk y (some false)

theorem Link.respond (b : p.Link heap d) (fb : p.Fallback heap d x M) (y : ℕ)
    (o : Option Bool) :
    p.Post heap M (p.endImage d x y (p.prog heap).init (p.answer d x y o))
      (p.filterOutput x y o) := by
  have hc := (p.device heap).code lead
  unfold answer
  cases e : p.mode with
  | first =>
    have first : p.filterOutput x y o = p.endPoint y o := by
      unfold filterOutput keepDigits later endPoint
      rw [e];rfl
    rw [first]
    exact b.publish fb y o
  | refill =>
    rw [e] at hc
    unfold filterOutput keepDigits later contractWords
    rw [e]
    cases o with
    | some v =>
      refine (b.publish fb y (some v)).before (R:=blank) ?_ (fun _ h => h.elim)
      unfold endPoint contractWords
      rw [e]
      cases v <;> refine through (path:=.block 2 [] (.branch true .stop)) hc ?_ <;>
        exact path%[2,rfl,rfl,rfl,kept% 13]
    | none =>
      refine (b.slow e fb y).before (R:=blank) ?_ (fun _ h => h.elim)
      unfold callIn across limitRegs lateRegs contractWords
      rw [e]
      refine through (path:=.block 2 [] (.branch false .stop)) hc ?_
      exact path%[2,rfl,rfl,rfl,kept% 31]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
