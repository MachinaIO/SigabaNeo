import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBegin
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReadSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDistanceRun

/-!
# Form the candidate, recompute its divisor and measure the distance
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Offer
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

variable {r : Trial.Prefix}

def fields (q : Trial.Params) (r : Trial.Prefix) : SymRegs :=
  (335,u (Trial.distance q r % 2^64))::(336,u (Trial.distance q r / 2^64))::
    push (Candidate.result q r) []

def proposed (t : Id p) (d : LoopState) (q : Trial.Params) (k : ℕ) (r : Trial.Prefix) :=
  (307,u 0)::(fields q r ++ Context.ballot t d q k)

def denom (d : LoopState) (e : ℕ) : LiftFix.Words :=
  [(141,d.i),(117,e),(125,d.norm)]

private theorem divisor (h : d.Ready base w q) :
    Yields (block 359 5) (denom d (extraCount base w)) [(307,0),(311,q.D)] := by
  have ⟨I,E⟩ := Begin.bounds h
  exact ⟨_,rfl,rfl,congrArg some ((Update.choose I E 1 2013265921 d.norm).trans h.den),trivial⟩

private def written (i : ℕ) := decide (307 ≤ i ∧ i ≤ 311)

theorem run (h : d.Ready p.base p.width q) (hs : Abs s 336 (Read.initial t d q k r)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 396 (proposed t d q k r) := by
  obtain ⟨v,l,hv⟩ := Candidate.run (R := R) (M := M) (N := N) (Entry.code t) h.valid
    (γ := Context.ballot t d q k) (r := r) (fun e he => (Context.ballot_regs e he).1) hs (by live)
  have bd := Begin.bounds h
  have a := enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := denom d (extraCount p.base p.width)) written hv
    ⟨bd.1.trans (by decide),bd.2.trans (by decide),h.length.trans (by decide),trivial⟩ (by live)
  have b := a.more (Entry.code t) 5 rfl (divisor h)
  obtain ⟨y,m,hy⟩ := b.leave ⟨by decide,h.valid.divisor.2.trans (by decide),trivial⟩ hv (by
    simp [push,Candidate.result,Context.ballot,Context.kept,Context.steady,Context.fixed,
      Context.complete,Context.destination,Entry.initial,written])
  have read : ∀ i v, look (push [(307,0),(311,q.D)] (push (Candidate.result q r)
      (Context.ballot t d q k))) i = some (u v) → v < 2^64 → y.regs i = some v :=
    fun i v e lt => (hy.2.2 i _ e).trans (congrArg some (toNat_ofNat_lt lt))
  have rem := h.valid.rem_lt
  have hd := h.valid.divisor.2
  obtain ⟨z,n,hz⟩ := Distance.run (R := R) (M := M) (N := N) (Entry.code t) (by
    simp [push,Candidate.result,Context.ballot,Context.kept,Context.steady,Context.fixed,
      Context.complete,Context.destination,Entry.initial,Distance.written]) hy
    (read _ (lo (Trial.value q r)) rfl (Hint.lo_lt _))
    (read _ (lo (Trial.center q)) rfl (Hint.lo_lt _))
    (read _ q.D rfl (by omega)) (read _ (Trial.rem q) rfl (by omega))
    (read _ 0 rfl (by decide)) (h.valid.delta r) hd rem
  exact ⟨z,l.before (m.before n),hz.sub (Live.sub (by live))⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Offer
