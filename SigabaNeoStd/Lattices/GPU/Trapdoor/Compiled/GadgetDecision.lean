import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetJob
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetQuick
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetExact
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetNominate

/-!
# The final exchange of a sampling round

Every lane reaches the acceptance shuffle. On a tie exactly one lane
accesses the private comparison frame and reads the three extra words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling.Draw
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine coeff lane)
open Octet (Complete)
open Scalar
open Read (attempts)

variable {p : Params} {k c w n : ℕ} {j : Job p k} {d : Draw}
    {M N : Mem} {b : Bool} {f : ℕ → Word64} {tape : Compiled.Tape}

theorem accept_code (d : Draw) : d.accept.Code gadget_kernel.body := by
  cases d
  · exact Shuffle.accept₁_code
  exact Shuffle.accept₂_code

def Next (d : Draw) (x : ℤ) (n : ℕ) (b : Bool) : Id p → Thread → Prop :=
  if b then d.End (some (x,n)) else d.Start n

private theorem resume {x : ℤ} (hn : n ≤ attempts)
    (tail : Complete j.goal M (d.Next x n b)) :
    Complete j.goal M (d.Received c x n b) := by
  refine tail.plain ?_
  intro t s _ h
  cases d with
  | lift v =>
    obtain ⟨y,step,post⟩ := Tail.lift (R := j.goal.read t) (M := M) (N := M)
      (v := v) (old := c) (j := x) (b := b) hn h
    exact ⟨y,step,by cases b <;> exact post⟩
  | digit i y hi hy =>
    obtain ⟨z,step,post⟩ := Tail.digit (R := j.goal.read t) (M := M) (N := M)
      (i := i) (x := y) (old := c) (j := x) (b := b) hn h
    exact ⟨z,step,by cases b <;> exact post⟩

private theorem decideAll {B : Id p → WriteSet}
    (hw : w < 8) (hn : n ≤ attempts) (update : Octet.Change j.goal M N B)
    (go : ∀ t s, coeff t = k → d.Sent f c w t s →
      Choice.FiniteLane (machine p) t (j.goal.read t) M N s (d.Ready f k c w n b t) (B t))
    (tail : Complete j.goal N (d.Next (Trial.value d.param (f w)) n b)) :
    Complete j.goal M (d.Sent f c w) := by
  have later := resume (c := c) hn tail
  have last : Complete j.goal N
      (Shuffle.Moved d.accept (d.flags f w b) w (d.Ready f k c w n b)) := by
    refine later.map ?_
    rintro t _ _ ⟨s,h,rfl⟩
    exact h.2
  exact last.collect (.shuffle d.accept_code hw (fun _ _ _ h => h.1)) update go

theorem fast (hw : w < 8) (hc : c+w < attempts) (yes : Trial.verdict d.param (f w) = some true)
    (tail : Complete j.goal M (d.End (some (Trial.value d.param (f w),c+w+1)))) :
    Complete j.goal M (d.Sent f c w) := by
  refine decideAll (n := c+w+1) (b := true) hw hc (.none _ _) ?_ tail
  intro t s ht hs
  obtain ⟨z,step,ready⟩ := d.quick (M := M) (N := M) (R := j.goal.read t) hc hw ht hs yes
  exact .plain step ready

/-- The private memory belongs to one physical lane, determined by the ballot. -/
theorem slow (hw : w < 8) (hc : c+w < attempts) (tie : Trial.verdict d.param (f w) = none)
    (room : c+w+1+3 ≤ attempts) (data : Read.Tape p (fun i => (tape i).val))
    (mem : Inputs p M)
    (tail : ∀ N, Inputs p N → Preserves M N →
      Complete j.goal N (d.Next (Trial.value d.param (f w)) (c+w+1+3)
        (Resolve.accept (Trial.params d.param (f w)
          ((cursor (Column.words tape k) (c+w+1)).take 3))))) :
    Complete j.goal M (d.Sent f c w) := by
  obtain ⟨u,hu,lu⟩ := Broadcast.exists_lane j.inside hw
  let x := Trial.params d.param (f w) ((cursor (Column.words tape k) (c+w+1)).take 3)
  let N := Resolve.after d.frame u x M
  let B (t : Id p) : WriteSet := if lane t = w then Depot.whole d.frame t else blank
  have unchanged (l : Loc) (h : ¬Depot.whole d.frame u l) : M l = N l :=
    (Resolve.after_other h).symm
  have update : Octet.Change j.goal M N B := by
    constructor
    · intro t _ l a
      unfold B at a
      split at a
      · exact Or.inl (Space.frame d l a)
      exact a.elim
    · exact fun l no => unchanged l fun a => no ⟨u,hu,by simpa only [B,lu,ite_true] using a⟩
  have keep : Preserves M N :=
    fun l no => unchanged l fun h => no (Depot.region.private h)
  refine decideAll (b := Resolve.accept x) (n := c+w+1+3) hw room update ?_
    (tail N (mem.change update) keep)
  intro t s ht hs
  by_cases hit : lane t = w
  · have eq : t = u := Broadcast.lane_unique ht hu (hit.trans lu.symm)
    subst t
    have step := d.exactLane (R := j.goal.read u) f tape hu lu (j.act hu) hw hs tie room data
      (fun i _ a => Or.inl (.inr (.inl ⟨i,a⟩))) mem.coins
      (fun l a => Or.inr (.inl (Space.frame d l a)))
    have same : Tie.tieWords tape u (c+w+1) = (cursor (Column.words tape k) (c+w+1)).take 3 :=
      by rw [Tie.tieWords,show coeff u = k from hu]
    rw [same] at step
    rw [show B u = Depot.whole d.frame u from ite_eq_left lu]
    exact step
  · obtain ⟨z,step,ready⟩ := d.lose (M := M) (N := N) (R := j.goal.read t)
      (Resolve.accept x) hc hw ht hs tie room (Ne.symm hit)
    rw [show B t = blank from ite_eq_right hit]
    exact .plain step ready

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling.Draw
