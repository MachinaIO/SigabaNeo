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
open RadixTrace (words cursor Pick)
open Read (prefixAt stop)

variable {p : Params} {k c w m : ℕ} {ε : ℝ≥0∞} {μ : PMF (Option ℤ)}
    {s : Stream.Slot ε m μ} {d : Draw p} {tape : Compiled.Tape} {M : Mem}
    {j : Job p k} {o : Option (ℤ × ℕ)}

private theorem offered (data : Read.Tape p tape) (mem : Inputs p M)
    (bind : Trial.Binding d.param s) (hc : c+s.words ≤ stop p)
    (e : Lanes.winner (cursor (words p.base p.width tape k) (stop p) c) s = w)
    (tail : Complete j.goal M (if w = 8 then d.Start (c+8*s.words) else
      d.Sent (prefixAt p d.param tape k c) c w)) :
    Complete j.goal M (d.Start c) := by
  rw [bind.step] at hc tail
  refine d.nominate hc j.active data (fun _ _ i _ h => Or.inl (.inr (.inl ⟨i,h⟩)))
    mem.coins ?_ tail
  have votes : Vote.votes d.param (prefixAt p d.param tape k c) =
      fun l => Lanes.active (Lanes.probe (cursor (words p.base p.width tape k) (stop p) c) s l) :=
    funext fun l => (bind.vote _ _ _ _).symm
  rw [votes]
  exact e

private theorem selected (data : Read.Tape p tape) (mem : Inputs p M)
    (bind : Trial.Binding d.param s)
    (hit : Pick (words p.base p.width tape k) (stop p) s c w)
    (tail : Complete j.goal M (d.Sent (prefixAt p d.param tape k c) c w)) :
    Complete j.goal M (d.Start c) := by
  have lt := Nat.le_mul_of_pos_left s.words (Nat.succ_pos w)
  refine offered data mem bind ((Nat.add_le_add_left lt _).trans hit.room) hit.index ?_
  rw [ite_eq_right hit.lane.ne]
  exact tail

private theorem tied {g : Words64 3 → Option ℤ} {q : Trial.Params} {r : Trial.Prefix}
    (h : Trial.ask q r = .tie g) :
    Trial.verdict q r = none ∧ g = Trial.exactResult q r := by
  unfold Trial.ask at h
  cases e : Trial.verdict q r <;> rw [e] at h
  · exact ⟨rfl,(Stream.Request.tie.inj h).symm⟩
  contradiction

private theorem afterTest (d : Draw p) (x : ℤ) (n : ℕ) (b : Bool) :
    (match (if b then some x else none) with
      | some z => d.End (p := p) (some (z,n))
      | none => d.Start n) = d.Next x n b := by
  cases b <;> rfl

private theorem compare (data : Read.Tape p tape) (mem : Inputs p M)
    (bind : Trial.Binding d.param s) (hit : Pick (words p.base p.width tape k) (stop p) s c w)
    {g : Words64 3 → Option ℤ}
    (req : Lanes.probe (cursor (words p.base p.width tape k) (stop p) c) s w = .tie g)
    (room : c+(w+1)*s.words+3 ≤ stop p)
    (tail : ∀ N, Inputs p N → Preserves M N → Complete j.goal N
      (match g ((cursor (words p.base p.width tape k) (stop p) (c+(w+1)*s.words)).take 3) with
      | some x => d.End (some (x,c+(w+1)*s.words+3))
      | none => d.Start (c+(w+1)*s.words+3))) :
    Complete j.goal M (d.Start c) := by
  rw [bind.probe_eq] at req
  obtain ⟨tie,rfl⟩ := tied req
  rw [bind.step] at room tail
  refine selected data mem bind hit (Draw.slow hit.lane tie room data mem ?_)
  intro N hn keep
  have out := tail N hn keep
  rw [Trial.exactResult,afterTest] at out
  exact out

private theorem rounds
    (tr : RadixTrace.Draw (words p.base p.width tape k) (stop p) s c o)
    (bind : Trial.Binding d.param s) (data : Read.Tape p tape) (mem : Inputs p M)
    (tail : ∀ N, Inputs p N → Preserves M N → Complete j.goal N (d.End o)) :
    Complete j.goal M (d.Start c) := by
  induction tr generalizing M with
  | @exhausted c no =>
    rw [bind.step] at no
    refine (tail M mem (.refl _)).map ?_
    intro t z _ h
    simpa only [Draw.Start,ite_eq_right (not_le.mpr no),Draw.End] using h
  | empty ok e _ ih =>
    refine offered data mem bind ok e ?_
    rw [ite_eq_left rfl]
    exact ih mem tail
  | @direct c w x hit req =>
    refine selected data mem bind hit ?_
    have room := hit.room
    rw [bind.step] at room tail
    rw [RadixTrace.request,bind.probe_eq,Trial.ask] at req
    rcases e : Trial.verdict d.param (prefixAt p d.param tape k c w) with _ | _ | _ <;>
      unfold prefixAt at e <;> rw [e] at req
    · cases req
    · cases req
    · cases req
      exact Draw.fast hit.lane room e (tail M mem (.refl _))
  | short hit req far =>
    refine selected data mem bind hit ?_
    have room := hit.room
    rw [bind.step] at room far
    rw [RadixTrace.request,bind.probe_eq] at req
    exact (tail M mem (.refl _)).plain fun _ _ _ h =>
      d.short room hit.lane h (tied req).1 far
  | accept hit req room yes =>
    refine compare data mem bind hit req room ?_
    rw [yes]
    exact tail
  | retry hit req room no _ ih =>
    refine compare data mem bind hit req room ?_
    rw [no]
    exact fun _ hn keep => ih hn (fun _ hx h => tail _ hx (keep.trans h))

/-- From the start of a stage to the common digit guard. -/
theorem Draw.execute (d : Draw p) (hc : c ≤ stop p)
    (tr : RadixTrace.Draw (words p.base p.width tape k) (stop p) s c o)
    (bind : Trial.Binding d.param s) (data : Read.Tape p tape) (mem : Inputs p M)
    (tail : ∀ N, Inputs p N → Preserves M N → Complete j.goal N (d.End o)) :
    Complete j.goal M (fun t z => Abs z 166 (Context.loop t d.state c)) := by
  refine (rounds tr bind data mem tail).plain ?_
  intro t z _ hz
  obtain ⟨y,l,hy⟩ := Hint.prepare (R := j.goal.read t) (M := M) (N := M) d.ready hz
  by_cases fit : c+d.param.step ≤ stop p
  · obtain ⟨a,r,ha⟩ := StreamGuard.pass (R := j.goal.read t) (M := M) (N := M) d.ready fit hy
    obtain ⟨b,u,hb⟩ := Begin.run (R := j.goal.read t) (M := M) (N := M) d.ready ha
    exact ⟨b,l.before (r.before u),by rw [Draw.Start,ite_eq_left fit]; exact hb⟩
  obtain ⟨b,u,hb⟩ := StreamGuard.short (R := j.goal.read t) (M := M) (N := M)
    d.ready hc (not_le.mp fit) hy
  exact ⟨b,l.before u,by rw [Draw.Start,ite_eq_right fit]; exact hb⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
