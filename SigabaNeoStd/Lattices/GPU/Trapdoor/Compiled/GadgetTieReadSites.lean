import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTieGuard

/-!
# The winning lane computes the factors and loads its comparison coin
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open Entry (Params Id machine lane coeff Active)
open LiftFix (lo)
open Distance.Trace (enter push)
open Sum.DecisionFirst.FP (look_mem)

namespace Draw

variable {p : Params} {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread} {ρ : SymRegs}
  {f : ℕ → Trial.Prefix} {k c w n : ℕ} {b : Bool} {d : Draw p}

open Read (stop)
open SigabaNeo.Lattices.Trapdoor.MP12 Stream

variable {tape : Compiled.Tape}

def tieWords (tape : Compiled.Tape) (t : Id p) (n : ℕ) : Words64 3 :=
  (RadixTrace.cursor (RadixTrace.words p.base p.width tape (coeff t)) (stop p) n).take 3

private def factors (q : Trial.Params) : LiftFix.Words :=
  [(465,q.b),(466,2^q.g),(468,q.a)]

noncomputable def packed (d : Draw p) (f : ℕ → Trial.Prefix) (n : ℕ) (tape : Compiled.Tape)
    (t : Id p) : SymRegs :=
  (474,u (Read.row t tape n).val)::(480,u (Read.row t tape (n+1)).val)::
    (486,u (Read.row t tape (n+2)).val)::push (factors d.param) (d.exactInput f (lane t) n t)

private theorem prepare (hs : Abs s 534 (d.exactInput f (lane t) n t)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z 541 (push (factors d.param) (d.exactInput f (lane t) n t)) := by
  let W := fun i => decide (462 ≤ i ∧ i ≤ 468)
  obtain ⟨hi,he⟩ := Begin.bounds d.ready
  have a := enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := (242,before d.state.i (extraCount p.base p.width))::
      Begin.ctrl d.state (extraCount p.base p.width)) W hs
    ⟨pred_lt _ _,by omega,by omega,d.ready.power.trans (by decide),
      d.ready.length.trans (by decide),trivial⟩ (by live)
  have rhs : AluOp.selp.apply [Begin.cut d.state,1,
      (AluOp.setp .gt 32 false).apply [d.state.i,extraCount p.base p.width]] = d.param.b := by
    rw [Update.greater (by omega) (by omega),Begin.second d.ready]
  have x := a.segment (Entry.code t) 7 rfl (σ := factors d.param)
    ⟨_,rfl,congrArg some rhs,congrArg some (congrArg (2^·) d.ready.bits.symm),
      congrArg some (Begin.first d.ready),trivial⟩
  exact x.leave ⟨d.valid.second.2.trans (by decide),d.valid.width.trans_lt (by decide),
    d.valid.first.2.trans (by decide),trivial⟩ hs (by
      simp [exactInput,Offer.fields,Candidate.result,push,shared,Context.kept,
        Context.steady,Context.fixed,Context.complete,Context.destination,Entry.initial,W])

theorem loadCoin (a : Active t) (data : Read.Tape p tape)
    (hr : ∀ i l, p.coins.field 8 i l → R l) (room : n+3 ≤ stop p)
    (hs : Abs s 534 (d.exactInput f (lane t) n t)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 559 (d.packed f n tape t) := by
  have bound : stop p ≤ 2184 := column_le p.base d.ready.width
  have small : n+2 < 2^22 := by omega
  obtain ⟨y,l,hy⟩ := prepare (R := R) (M := (machine p).init) (N := N) hs
  have x := Read.readWord data a (show n < stop p by omega) hr
  have y₁ := Read.readWord data a (show n+1 < stop p by omega) hr
  have y₂ := Read.readWord data a (show n+2 < stop p by omega) hr
  rw [← Read.address p.coins.addr (coeff t) (show n < 2^22 by omega)] at x
  rw [← Read.addressNext p.coins.addr (coeff t) small 1 (by decide)] at y₁
  rw [← Read.addressNext p.coins.addr (coeff t) small 2 (by decide)] at y₂
  obtain ⟨z,m,hz⟩ := straight (R := R) (M := (machine p).init) (N := N) hy
    (Entry.code t) (Entry.window t) 18
    [u (Read.row t tape n).val,u (Read.row t tape (n+1)).val,u (Read.row t tape (n+2)).val]
    (d.packed f n tape t) rfl ⟨x,y₁,y₂,by live⟩
  exact ⟨z,l.before m,hz⟩

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
