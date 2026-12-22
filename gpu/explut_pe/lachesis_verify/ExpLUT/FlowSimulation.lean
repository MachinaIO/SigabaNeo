import ExpLUT.FlowTransfer

/-! Costed reduction from graph contracts to the real byte-backed checker for arbitrary memory instances. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

variable {g : Graph} {p : Contract} {r : Runner g p}
    {x : File} {w fuel : Nat} {f : Replay.Frame} {m : Bytes}

/-- A local proof rule for a projected node. The proof descends on the real
    instruction budget, including every suppressed control path. -/
theorem Safe.step {i b : Nat} (pos : 0 < b)
    (ok : (g.node i).ok p x w (Pays g p b)) :
    Safe g p i x w b := by
  intro r fuel
  induction fuel with
  | zero =>
    intro f m _ le
    omega
  | succ fuel ih =>
    intro f m eq le s
    refine Pending.step ⟨?_,?_⟩ s
    · intro j hs f' m' ht s'
      simp only [Graph.skip,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
      exact ih f' m' (by rw [ht,← hs.1,eq]) (by rw [ht]; omega) s'
    · rw [eq]
      exact Node.weaken ok fun _ _ _ h f' m' ht s' => h.finish (by omega) ht s'

/-- If the graph passes translation validation, a budget for its initial node
    is a budget for the actual checked drive, for every represented memory. -/
theorem Safe.drive {b : Nat}
    (a : Safe g p (g.atPC r.e.entry).key x w b)
    (start : Live r.plan r.e.start) (h : Agrees g.track x r.e.start)
    (hm : r.inv w m) (hf : b + (g.atPC r.e.entry).gap ≤ fuel) :
    Finishes r fuel { pc := r.e.entry } m := by
  apply a r fuel _ _ rfl hf
  have he : (Replay.Frame.mk r.e.entry {}).view r.e = r.e.start := by
    simp [Replay.Frame.view,Env.start]
  exact ⟨by rw [he]; exact start,
    by rw [he]; exact h, hm⟩

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Safe.step
#print axioms Flow.Safe.drive
end ExpLUT
