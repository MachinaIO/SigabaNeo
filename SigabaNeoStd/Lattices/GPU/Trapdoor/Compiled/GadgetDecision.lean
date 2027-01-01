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
open RadixTrace (words cursor)

variable {p : Params} {k c w n : ℕ} {j : Job p k} {d : Draw p}
    {M N : Mem} {b : Bool} {f : ℕ → Trial.Prefix} {tape : Compiled.Tape}

private theorem resume {x : ℤ} (hn : n ≤ Read.stop p)
    (tail : Complete j.goal M (d.Next x n b)) :
    Complete j.goal M (d.Received x n b) := by
  refine tail.plain ?_
  intro t s _ h
  exact receive (R := j.goal.read t) (M := M) (N := M) hn h

private theorem decideAll {B : Id p → WriteSet}
    (hw : w < 8) (hn : n ≤ Read.stop p) (update : Octet.Change j.goal M N B)
    (go : ∀ t s, coeff t = k → d.Sent f c w t s →
      Choice.FiniteLane (machine p) t (j.goal.read t) M N s (d.Ready f k w n b t) (B t))
    (tail : Complete j.goal N (d.Next (Trial.value d.param (f w)) n b)) :
    Complete j.goal M (d.Sent f c w) := by
  have later := resume hn tail
  have last : Complete j.goal N
      (Shuffle.Moved Shuffle.accept (d.flags f w b) w (d.Ready f k w n b)) := by
    refine later.map ?_
    rintro t _ _ ⟨s,h,rfl⟩
    exact h.2
  exact last.collect (.shuffle (Shuffle.accept_code p.base p.width) hw (fun _ _ _ h => h.1)) update go

theorem fast (hw : w < 8) (hc : d.next c w ≤ Read.stop p) (yes : Trial.verdict d.param (f w) = some true)
    (tail : Complete j.goal M (d.End (some (Trial.value d.param (f w),d.next c w)))) :
    Complete j.goal M (d.Sent f c w) := by
  refine decideAll (n := d.next c w) (b := true) hw hc (.none _ _) ?_ tail
  intro t s ht hs
  obtain ⟨z,step,ready⟩ := d.quick (M := M) (N := M) (R := j.goal.read t) hc hw ht hs yes
  exact .plain step ready

/-- The private memory belongs to one physical lane, determined by the ballot. -/
theorem slow (hw : w < 8) (tie : Trial.verdict d.param (f w) = none)
    (room : d.next c w+3 ≤ Read.stop p) (data : Read.Tape p tape)
    (mem : Inputs p M)
    (tail : ∀ N, Inputs p N → Preserves M N →
      Complete j.goal N (d.Next (Trial.value d.param (f w)) (d.next c w+3)
        (Resolve.accept (Trial.params d.param (f w)
          ((cursor (words p.base p.width tape k) (Read.stop p) (d.next c w)).take 3))))) :
    Complete j.goal M (d.Sent f c w) := by
  obtain ⟨u,hu,lu⟩ := Broadcast.exists_lane j.inside hw
  let x := Trial.params d.param (f w) ((cursor (words p.base p.width tape k) (Read.stop p) (d.next c w)).take 3)
  let N := Resolve.after Exact.site.f u x M
  let B (t : Id p) : WriteSet := if lane t = w then Depot.whole Exact.site.f t else blank
  have unchanged (l : Loc) (h : ¬Depot.whole Exact.site.f u l) : M l = N l :=
    (Resolve.after_other h).symm
  have update : Octet.Change j.goal M N B := by
    constructor
    · intro t _ l a
      unfold B at a
      split at a
      · exact Or.inl (a)
      exact a.elim
    · exact fun l no => unchanged l fun a => no ⟨u,hu,by simpa only [B,lu,ite_true] using a⟩
  have keep : Preserves M N :=
    fun l no => unchanged l fun h => no (Depot.region.private h)
  refine decideAll (b := Resolve.accept x) (n := d.next c w+3) hw room update ?_
    (tail N (mem.change update) keep)
  intro t s ht hs
  by_cases hit : lane t = w
  · have eq : t = u := Broadcast.lane_unique ht hu (hit.trans lu.symm)
    subst t
    have step := d.exactLane (R := j.goal.read u) f tape hu lu (j.act hu) hw hs tie room data
      (fun i _ a => Or.inl (.inr (.inl ⟨i,a⟩))) mem.coins
      (fun l a => Or.inr (.inl (a)))
    dsimp only at step
    have same : tieWords tape u (d.next c w) = (cursor (words p.base p.width tape k) (Read.stop p) (d.next c w)).take 3 :=
      by rw [tieWords,show coeff u = k from hu]
    rw [same] at step
    rw [show B u = Depot.whole Exact.site.f u from ite_eq_left lu]
    exact step
  · obtain ⟨z,step,ready⟩ := d.lose (M := M) (N := N) (R := j.goal.read t)
      (Resolve.accept x) hw ht hs tie room (Ne.symm hit)
    rw [show B t = blank from ite_eq_right hit]
    exact .plain step ready

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling.Draw
