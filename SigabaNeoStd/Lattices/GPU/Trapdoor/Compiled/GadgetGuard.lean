import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCenter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReadTape

/-!
# The tape guard before the first ballot

The exact division is already known to have succeeded. An incomplete
prefix at the cursor returns failure without reading the tape.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.StreamGuard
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

theorem wide (h : Trial.Valid q) :
    (AluOp.setp .gt 64 false).apply [2^q.k,2097152] = Candidate.pickWide q.k := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h.shift
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq,
    Candidate.pickWide]
  generalize 2^q.k = n at *
  split_ifs <;> omega

theorem step (q : Trial.Params) :
    AluOp.selp.apply [2,1,Candidate.pickWide q.k] = q.step := by
  unfold Candidate.pickWide Trial.Params.step stepWords
  split <;> rfl

theorem flag (hk : k < 2^32) (hl : l < 2^32) :
    (AluOp.setp .gt 32 false).apply [k,l] = if l < k then 1 else 0 := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  split_ifs <;> omega

theorem half (h : Trial.Valid q) : 2^q.k < 2^64 :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) h.shift).trans_lt (by decide)

theorem wide_fit (q : Trial.Params) : Candidate.pickWide q.k < 2^64 := by
  unfold Candidate.pickWide
  split <;> decide

theorem step_fit (q : Trial.Params) : q.step < 2^64 := by
  rcases q.steps with h|h <;> rw [h] <;> decide

def inputs (q : Trial.Params) (k : ℕ) : LiftFix.Words :=
  [(235,0),(139,0),(140,0),(176,2^q.k),(142,k)]

def result (q : Trial.Params) (stop k : ℕ) : LiftFix.Words :=
  [(241,if stop < k+q.step then 1 else 0),(236,0),(237,0),
   (238,Candidate.pickWide q.k),(239,q.step)]

def written (r : ℕ) := decide (236 ≤ r ∧ r ≤ 241)

private theorem test (h : Trial.Valid q) (hw : w ≤ 60) (hk : k ≤ columnWords base w) :
    Yields (((kernel base w).body.drop 279).take 6) (inputs q k)
      (result q (columnWords base w) k) := by
  have := column_le base hw
  have := q.steps
  refine Yields.alu (ws := [2^q.k,2097152]) rfl rfl rfl (wide h) ?_
  refine Yields.alu (ws := [2,1,Candidate.pickWide q.k]) rfl rfl rfl (step q) ?_
  refine Yields.alu (ws := [k,q.step]) (v := k+q.step) rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega)) ?_
  exact ⟨_,rfl,congrArg some (flag (by omega) (by omega)),by live⟩

def ready (t : Id p) (d : LoopState) (q : Trial.Params) (k : ℕ) : SymRegs :=
  (238,u (Candidate.pickWide q.k))::(239,u q.step)::Hint.finished t d q k

private theorem run (h : d.Ready p.base p.width q) (hk : k ≤ Read.stop p)
    (hs : Abs s 276 (Hint.finished t d q k)) :
    Trace (machine p) t R M N written s 285 (result q (Read.stop p) k) := by
  have size := column_le p.base h.width
  have small := hk.trans size
  have a := enter (P := machine p) (t := t) (R := R) (M := M) (N := N) (ρ := inputs q k)
    written hs ⟨by decide,by decide,by decide,half h.valid,by omega,trivial⟩ (by live)
  have b := a.more (Entry.code t) 2 rfl (σ := inputs q k) ⟨_,rfl,by live⟩
  have c := b.fall (Entry.code t) (p := 235) (dest := 2618) rfl rfl
  exact c.segment (Entry.code t) 6 rfl (test h.valid h.width hk)

private theorem result_fit (q : Trial.Params) (l k : ℕ) : Trace.fits (result q l k) :=
  ⟨by split <;> decide,by decide,by decide,wide_fit q,step_fit q,trivial⟩

private theorem frame : ∀ a ∈ Hint.finished t d q k, written a.1 = false := by
  simp [Hint.finished,Hint.divided,push,Context.loop,Context.steady,Context.fixed,
    Context.complete,Context.destination,Entry.initial,written]

theorem short (h : d.Ready p.base p.width q) (hk : k ≤ Read.stop p)
    (no : Read.stop p < k+q.step) (hs : Abs s 276 (Hint.finished t d q k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 2618 (Context.missing t d) := by
  have r := run (R := R) (M := M) (N := N) h hk hs
  have c := r.jump (Entry.code t) (p := 241) (dest := 2618) rfl
    (congrArg some (ite_eq_left no))
  obtain ⟨z,l,hz⟩ := c.leave (result_fit _ _ _) hs frame
  exact ⟨z,l,hz.sub (Live.sub (by live))⟩

theorem pass (h : d.Ready p.base p.width q) (ok : k+q.step ≤ Read.stop p)
    (hs : Abs s 276 (Hint.finished t d q k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 286 (ready t d q k) := by
  have r := run (R := R) (M := M) (N := N) h (by omega) hs
  have c := r.fall (Entry.code t) (p := 241) (dest := 2618) rfl
    (congrArg some (ite_eq_right (not_lt.mpr ok)))
  obtain ⟨z,l,hz⟩ := c.leave (result_fit _ _ _) hs frame
  exact ⟨z,l,hz.sub (Live.sub (by live))⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.StreamGuard
