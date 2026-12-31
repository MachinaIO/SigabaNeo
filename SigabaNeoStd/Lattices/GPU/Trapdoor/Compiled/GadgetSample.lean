import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDecision

/-!
# A complete scalar draw by eight lanes

Induct on the tape trace. Empty ballots and rejected exact decisions
consume different numbers of words. The continuation receives the
actual cursor and unchanged nonlocal bytes in both cases.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Stream
open scoped ENNReal
open Entry (Params Id coeff)
open Octet (Complete)
open Read (attempts)
open Column (words)

variable {p : Params} {k c w m : ℕ} {ε : ℝ≥0∞} {μ : PMF (Option ℤ)}
    {s : Stream.Slot ε m μ} {d : Draw} {tape : Compiled.Tape} {M : Mem}
    {j : Job p k} {o : Option (ℤ × ℕ)}

private theorem offered (data : Read.Tape p (fun i => (tape i).val)) (mem : Inputs p M)
    (bind : Trial.Binding d.param s) (hc : c < attempts)
    (e : Lanes.winner (cursor (words tape k) c) s = w)
    (tail : Complete j.goal M (if w = 8 then d.Start (c+8) else
      d.Sent (fun l => words tape k (c+l)) c w)) :
    Complete j.goal M (d.Start c) := by
  refine d.nominate hc j.active data (fun _ _ i _ h => Or.inl (.inr (.inl ⟨i,h⟩)))
    mem.coins ?_ tail
  have votes : Vote.votes d.param (fun l => words tape k (c+l)) =
      fun l => Lanes.active (Lanes.probe (cursor (words tape k) c) s l) :=
    funext fun l => (bind.vote tape k c l).symm
  rw [votes]
  exact e

private theorem selected (data : Read.Tape p (fun i => (tape i).val)) (mem : Inputs p M)
    (bind : Trial.Binding d.param s) (hit : Pick (words tape k) s c w)
    (tail : Complete j.goal M (d.Sent (fun l => words tape k (c+l)) c w)) :
    Complete j.goal M (d.Start c) := by
  refine offered data mem bind (lt_of_le_of_lt (Nat.le_add_right c w) hit.room) hit.index ?_
  rw [ite_eq_right hit.lane.ne]
  exact tail

private theorem tied {g : Words64 3 → Option ℤ} {q : Trial.Params} {r : Word64}
    (h : Trial.ask q r = .tie g) :
    Trial.verdict q r = none ∧ g = Trial.exactResult q r := by
  unfold Trial.ask at h
  cases e : Trial.verdict q r <;> rw [e] at h
  · exact ⟨rfl,(Stream.Request.tie.inj h).symm⟩
  contradiction

private theorem afterTest (d : Draw) (x : ℤ) (n : ℕ) (b : Bool) :
    (match (if b then some x else none) with
      | some z => d.End (p := p) (some (z,n))
      | none => d.Start n) = d.Next x n b := by
  cases b <;> rfl

private theorem compare (data : Read.Tape p (fun i => (tape i).val)) (mem : Inputs p M)
    (bind : Trial.Binding d.param s) (hit : Pick (words tape k) s c w)
    {g : Words64 3 → Option ℤ} (req : Lanes.probe (cursor (words tape k) c) s w = .tie g)
    (room : c+w+1+3 ≤ attempts)
    (tail : ∀ N, Inputs p N → Preserves M N → Complete j.goal N
      (match g ((cursor (words tape k) (c+w+1)).take 3) with
      | some x => d.End (some (x,c+w+1+3))
      | none => d.Start (c+w+1+3))) :
    Complete j.goal M (d.Start c) := by
  rw [bind.probe_eq] at req
  obtain ⟨tie,rfl⟩ := tied req
  refine selected data mem bind hit (Draw.slow hit.lane hit.room tie room data mem ?_)
  intro N hn keep
  have out := tail N hn keep
  rw [Trial.exactResult,afterTest] at out
  exact out

theorem Trace.execute (tr : Trace (words tape k) s c o) (bind : Trial.Binding d.param s)
    (data : Read.Tape p (fun i => (tape i).val)) (mem : Inputs p M)
    (tail : ∀ N, Inputs p N → Preserves M N → Complete j.goal N (d.End o)) :
    Complete j.goal M (d.Start c) := by
  induction tr generalizing M with
  | @exhausted c stop =>
    refine (tail M mem (.refl _)).map ?_
    intro t z _ h
    have no := not_lt.mpr stop
    cases d <;> simpa only [Draw.Start,Tail.liftNext,Tail.digitNext,ite_eq_right no,Draw.End] using h
  | empty ok e _ ih =>
    refine offered data mem bind ok e ?_
    rw [ite_eq_left rfl]
    exact ih mem tail
  | @direct c w x hit req =>
    refine selected data mem bind hit ?_
    rw [bind.probe_eq,Trial.ask] at req
    rcases e : Trial.verdict d.param (words tape k (c+w)) with _ | _ | _ <;>
      rw [e] at req
    · cases req
    · cases req
    · cases req
      exact Draw.fast hit.lane hit.room e (tail M mem (.refl _))
  | short hit req far =>
    refine selected data mem bind hit ?_
    rw [bind.probe_eq] at req
    exact (tail M mem (.refl _)).plain fun _ _ ht h =>
      d.short hit.room hit.lane ht h (tied req).1 far
  | accept hit req room yes =>
    refine compare data mem bind hit req room ?_
    rw [yes]
    exact tail
  | retry hit req room no _ ih =>
    refine compare data mem bind hit req room ?_
    rw [no]
    exact fun _ hn keep => ih hn (fun _ hx h => tail _ hx (keep.trans h))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
