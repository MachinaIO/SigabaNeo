import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetGuard

/-!
# Selecting the width factors and preparing the eight-lane ballot
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Begin
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open Geometric
open LiftFix (lo hi Yields)
open Distance (Trace)
open Distance.Trace (block enter push)
open Entry (Params Id machine coeff lane)

variable {base w e k l : ℕ} {q : Trial.Params} {d : LoopState}
  {p : Params} {t : Id p} {s : Thread} {R : WriteSet} {M N : Mem}

open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Reciprocal (carry scale64 carry_exact)
open StreamGuard (step_fit half)

def ctrl (d : LoopState) (e : ℕ) : LiftFix.Words :=
  [(141,d.i),(117,e),(121,d.weight),(125,d.norm)]

def source (d : LoopState) (e : ℕ) (q : Trial.Params) (l : ℕ) : LiftFix.Words :=
  (239,q.step)::(128,l)::(176,2^q.k)::ctrl d e

def values (d : LoopState) (e : ℕ) (q : Trial.Params) (l : ℕ) : LiftFix.Words :=
  (242,before d.i e)::(251,l*q.step)::(252,2^q.k-1)::(253,8*q.step)::
    Reciprocal.factors q.a q.b

def cut (d : LoopState) :=
  (AluOp.sub 64).apply [d.norm,(AluOp.mulWide 32 false).apply [d.weight,d.weight]]

theorem bounds (h : d.Ready base w q) : d.i < 2^31 ∧ extraCount base w < 2^31 :=
  ⟨h.index.trans_le (h.width.trans (by decide)),
    (Nat.sub_le _ _).trans_lt (h.width.trans_lt (by decide))⟩

theorem first (h : d.Ready base w q) :
    AluOp.selp.apply [1,d.norm,before d.i (extraCount base w)] = q.a := by
  rw [before,Update.select]
  exact h.a

theorem second (h : d.Ready base w q) :
    AluOp.selp.apply [cut d,1,before (extraCount base w) d.i] = q.b := by
  rw [before,Update.select,← h.b,LoopState.second]
  split
  · rename_i gt
    have pos := h.valid.second.1
    rw [← h.b,LoopState.second,ite_eq_left gt] at pos
    exact Update.prev h.power h.length (by omega)
  rfl

theorem shift (q : Trial.Params) :
    (AluOp.shl 32).apply [q.step,3] = 8*q.step := by
  rcases q.steps with e|e <;> rw [e] <;> rfl

theorem mask (h : Trial.Valid q) :
    (AluOp.add 64).apply [2^q.k,18446744073709551615] = 2^q.k-1 := by
  have u := half h
  have v := Nat.two_pow_pos q.k
  rw [AluOp.apply]
  omega

theorem displacement (q : Trial.Params) (hl : l < 8) :
    (AluOp.mulLo 32).apply [q.step,l] = l*q.step := by
  rw [AluOp.apply,Nat.mul_comm]
  apply Nat.mod_eq_of_lt
  rcases q.steps with e|e <;> rw [e] <;> omega

private theorem calculate (h : d.Ready base w q) (hl : l < 8) :
    Yields (block 286 14) (source d (extraCount base w) q l)
      (values d (extraCount base w) q l) := by
  have ⟨I,E⟩ := bounds h
  let n := extraCount base w
  refine Yields.alu (ws := [d.i,n]) (v := before d.i n) rfl rfl rfl
    (Update.less (by omega) (by dsimp [n]; omega)) ?_
  refine Yields.alu (ws := [d.weight,d.weight])
    (v := (AluOp.mulWide 32 false).apply [d.weight,d.weight]) rfl rfl rfl rfl ?_
  refine Yields.alu (ws := [d.norm,(AluOp.mulWide 32 false).apply [d.weight,d.weight]])
    (v := cut d) rfl rfl rfl rfl ?_
  refine Yields.alu (ws := [d.i,n]) (v := before n d.i) rfl rfl rfl
    (Update.greater (by omega) (by dsimp [n]; omega)) ?_
  have z := Reciprocal.split (by decide : 0 < 2^64)
  refine Yields.alu (ws := [0]) (v := 0)
    rfl rfl rfl rfl ?_
  refine Yields.alu (ws := [0]) (v := fromWord .rp 0)
    rfl rfl z.up rfl ?_
  refine Yields.flt (ws := [fromWord .rp 0,scale64])
    carry_exact.2 rfl rfl rfl ?_
  refine Yields.alu (ws := [0]) (v := fromWord .rm 0)
    rfl rfl z.down rfl ?_
  refine Yields.flt (ws := [fromWord .rm 0,scale64])
    carry_exact.1 rfl rfl rfl ?_
  exact ⟨_,rfl,rfl,congrArg some (displacement q hl),congrArg some (mask h.valid),
    congrArg some (shift q),congrArg some (first h),congrArg some (second h),rfl,rfl,trivial⟩

theorem fit_ctrl (h : d.Ready base w q) : Trace.fits (ctrl d (extraCount base w)) :=
  ⟨(bounds h).1.trans (by decide),(bounds h).2.trans (by decide),
    h.power.trans (by decide),h.length.trans (by decide),trivial⟩

private theorem fit_values (h : d.Ready base w q) (hl : l < 8) :
    Trace.fits (values d (extraCount base w) q l) := by
  have H := half h.valid
  have step := q.steps
  refine ⟨pred_lt _ _,?_,by omega,by omega,Reciprocal.fits (h.valid.first.2.trans (by decide))
    (h.valid.second.2.trans (by decide))⟩
  rcases step with e|e <;> rw [e] <;> omega

private def setup (i : ℕ) := decide (242 ≤ i ∧ i ≤ 255)
private def invert (i : ℕ) := decide (256 ≤ i ∧ i ≤ 268)

theorem run (h : d.Ready p.base p.width q)
    (hs : Abs s 286 (StreamGuard.ready t d q k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 313 (Context.ballot t d q k) := by
  have ll := Entry.lane_lt t
  have a := enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := source d (extraCount p.base p.width) q (lane t)) setup hs
    ⟨step_fit _,by omega,half h.valid,fit_ctrl h⟩ (by live)
  have b := a.more (Entry.code t) 14 rfl (calculate h ll)
  obtain ⟨y,l,hy⟩ := b.leave (fit_values h ll) hs (by
    simp [StreamGuard.ready,Hint.finished,Hint.divided,push,Context.loop,Context.steady,
      Context.fixed,Context.complete,Context.destination,Entry.initial,setup])
  have ha := h.valid.first.2.trans (by decide : (2:ℕ)^63 < 2^64)
  have hb := h.valid.second.2.trans (by decide : (2:ℕ)^63 < 2^64)
  have c := enter (P := machine p) (t := t) (R := R) (M := M) (N := N) invert hy
    (Reciprocal.fits ha hb) (by live)
  have g := c.more (Entry.code t) 13 rfl
    (Reciprocal.reciprocals ⟨h.valid.first.1,ha⟩ ⟨h.valid.second.1,hb⟩)
  obtain ⟨z,m,hz⟩ := g.leave (Reciprocal.computed_fit _ _) hy (by
    simp [values,Reciprocal.factors,Reciprocal.high,push,StreamGuard.ready,Hint.finished,
      Hint.divided,Context.loop,Context.steady,Context.fixed,Context.complete,
      Context.destination,Entry.initial,invert])
  exact ⟨z,l.before m,hz.sub (Live.sub (by live))⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Begin
