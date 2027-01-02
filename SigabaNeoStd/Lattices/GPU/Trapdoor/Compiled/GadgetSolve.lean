import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetSuffix

/-! # Returning the exact test and preserving the other seven lanes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan

set_option maxRecDepth 64000
set_option maxHeartbeats 9400000


namespace Draw
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


open Choice (FiniteLane)

private theorem untouched {rs : Bindings}
    (frame : ∀ i < 719, i ≠ 203 → ∀ x, s.regs i = some x → z.regs i = some x)
    (low : rs.all (fun i => decide (i.1 < 719 ∧ i.1 ≠ 203)) = true)
    (h : holds s rs) : holds z rs := by
  induction rs with
  | nil => trivial
  | cons a _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at low
    obtain ⟨lt,ne⟩ := of_decide_eq_true low.1
    exact ⟨frame _ lt ne _ h.1,ih low.2 h.2⟩

private theorem onTie (o : Option Bool) (b : Bool) (h : o.isNone = true) :
    b = o.getD b := by cases o <;> first | rfl | contradiction

theorem tied_report (tie : a.tied pos = true) (winner : a.winner pos = i) :
    (a.test pos i).accept (a.suffix pos 0) (a.suffix pos 1) (a.suffix pos 2) =
      a.reported pos i := by
  rw [reported,ite_eq_left winner]
  subst i
  exact onTie _ _ tie

def fromCall (a : Draw p) (pos i : ℕ) := point 3230
  ([(719,(a.reported pos i).toNat),(723,a.advance pos)] ++ a.carry pos i)

theorem resumeAt (heap : List Alloc) (u : p.Id) (a : Draw p) (pos i : ℕ) :
    Through (p.prog heap) u blank blank M (a.fromCall pos i) M (a.sendResult pos i) := by
  refine Through.chain (z:=a.confirm pos i) ?_ (announce (P:=p.prog heap) (t:=u) rfl a pos i)
  refine through (C:=gadget_kernel.body) (path:=.block 1 [] .stop) rfl ?_
  exact path%[1,rfl,rfl,kept% 59]

theorem Valid.call (h : a.Valid) (f : Source p heap a.tape M) (u : p.Id)
    (tie : a.tied pos = true) (fit : a.used pos+3 ≤ p.limit) (winner : a.winner pos = i) :
    ∃ N : Mem, ∀ s, Live s (a.resolving pos i) →
      FiniteLane (p.prog heap) u (readLane u) M N s
        (fun z => Live z (a.sendResult pos i)) (scratch u) := by
  have lt (j : ℕ) : a.suffix pos j < 2^64 := (a.tape _).isLt
  obtain ⟨N,run⟩ := Resolve.gadgetCall (val:=(a.offer pos i).value) (pos:=a.advance pos)
    (Resolve.ready .gadget (p.call heap) u) (h.test pos i) M (lt 0) (lt 1) (lt 2)
  refine ⟨N,fun s hs => ?_⟩
  obtain ⟨x,l,hx⟩ := (h.inputs f u fit i).receive hs M
  have enter := run x (hx.cut rfl (kept% 14)) (hx.reg 723 _ rfl)
  have after (z : Thread)
      (hz : Resolve.GadgetOutput (a.resolve pos i) (a.advance pos) x z) :
      FiniteLane (p.prog heap) u (scratch u) N N z
        (fun t => Live t (a.sendResult pos i)) blank := by
    have flag : Live z (Resolve.gadgetValue (a.reported pos i) (a.advance pos)) := by
      rw [← tied_report tie winner]
      exact hz.value
    have kept : holds z (a.carry pos i) :=
      untouched hz.kept rfl (hx.holds (kept% 57))
    have out : Live z (a.fromCall pos i) :=
      (Live.refl flag.safe).cut flag.pc ⟨flag.reg _ _ rfl,flag.reg _ _ rfl,kept⟩
    obtain ⟨w,path,hw⟩ := (resumeAt (M:=N) heap u a pos i).receive out N
    exact .plain (path.read (fun _ e => e.elim)) hw
  have done := (enter.bind after (fun _ e n => (n e).elim) (fun _ _ _ => rfl)).cast
    (U:=scratch u) (fun _ => ⟨fun x => x.elim id False.elim,Or.inl⟩)
  exact .before (l.read fun _ => Or.inl) (done.read fun _ => Or.inr)

theorem Valid.solution (h : a.Valid) (f : Source p heap a.tape M) (u : p.Id)
    (start : pos ≤ p.limit) (win : a.winner pos < 8)
    (fit : a.tied pos = true → a.used pos+3 ≤ p.limit) (hi : i < 8) :
    ∃ N : Mem, ∀ s, Live s (a.received pos i) →
      FiniteLane (p.prog heap) u (readLane u) M N s
        (fun z => Live z (a.sendResult pos i)) (scratch u) := by
  have hc : Screen.At .gadget (p.prog heap) u := rfl
  suffices Through (p.prog heap) u blank blank M (a.received pos i) M (a.confirm pos i) ∨
      (Through (p.prog heap) u blank blank M (a.received pos i) M (a.resolving pos i) ∧
        a.tied pos = true ∧ a.winner pos = i) by
    rcases this with fast|⟨pre,tie,who⟩
    · refine ⟨M,fun s hs => ?_⟩
      obtain ⟨v,path,hv⟩ := (fast.chain (announce hc a pos i)).receive hs M
      exact (FiniteLane.plain (path.read (S:=readLane u) (fun _ e => e.elim))
        (H:=fun z => Live z (a.sendResult pos i)) hv).keep
          (fun _ e => e.elim) (fun _ => Or.inr) (fun _ _ _ => rfl)
    · obtain ⟨N,run⟩ := h.call f u tie (fit tie) who
      refine ⟨N,fun s hs => ?_⟩
      obtain ⟨v,path,hv⟩ := pre.receive hs M
      exact .before (path.read fun _ e => e.elim) (run v hv)
  cases e : a.tied pos with
  | false => exact .inl (pass hc e i)
  | true =>
    have g := h.tieGuard (M:=M) hc start win e (fit e) hi
    split at g
    next eq => exact .inr ⟨g,rfl,eq⟩
    next => exact .inl g
end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
