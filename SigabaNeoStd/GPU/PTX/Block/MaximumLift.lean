import SigabaNeoStd.GPU.PTX.Block.MaximumGroup
import SigabaNeoStd.GPU.PTX.Block.Lift

/-! # Raising the rank of a maximum group

A member waiting at a rendezvous above the rank of a group cannot move
below that rank, yet every member halts in every completion of the run.
No such rendezvous is therefore enabled while the group runs, and the
same bounded run is valid at any larger rank without whole-group coverage. -/

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

namespace Rule

variable {X A : Type} {D E : Rule X A} {F : X → Prop} {x : X} {k : ℕ}

/-- `Rule.Bounded.protect` where the added moves may be excluded using the
whole remaining run of the smaller schedule, not only its next move. -/
theorem Bounded.enlargeRun (h : D.Bounded F k x)
    (edges : E.edge = D.edge)
    (allowed : ∀ a, D.permits a → E.permits a)
    (busy : ∀ m y, D.Bounded F m y → ∀ a z, E.permits a → E.edge y a z → D.permits a)
    (rely : ∀ y z, E.rely y z → D.rely y z)
    (trans : ∀ u v w, D.rely u v → D.rely v w → D.rely u w)
    (effect : ∀ y a z, D.effect y a z → E.effect y a z) :
    E.Bounded F k x := by
  induction h with
  | done finish => exact .done fun y hy => finish y (rely _ _ hy)
  | more enabled safe go ih =>
    refine .step fun y hy => ?_
    have here := (Bounded.more enabled safe go).stable (rely _ _ hy) trans
    constructor
    · obtain ⟨a,z,ha,hz⟩ := enabled y (rely _ _ hy)
      exact ⟨a,z,allowed _ ha,edges.symm ▸ hz⟩
    intro a z ha hz
    have ok := busy _ y here a z ha hz
    exact ⟨effect _ _ _ (safe y (rely _ _ hy) a z ok (edges ▸ hz)),
      ih y (rely _ _ hy) a z ok (edges ▸ hz)⟩

end Rule

namespace Maximum

variable {T : Type} {P : Machine T} {α : Type} [SemilatticeSup α] {w : Target α} {g : T → Prop} {r : ℕ} {cap : α}
  {R W : Loc → Prop} {N : Mem} {x : State T} {result : T → α}

/-- A member waiting above the rank of a remaining run has already halted:
no smaller move changes it, and it halts in the identity-environment
completion. -/
theorem Outcome.waits {k : ℕ} {u : State T} {s : T} {sc : Scope}
    (h : (group P g r w R W cap).Bounded (Outcome P g w cap result W N) k u)
    (hs : g s) (hr : r < level (.meet sc)) :
    reached (P.env s) (u.thread s) sc → halt P s (u.thread s) := by
  induction h with
  | @done _ u finish =>
    exact fun _ => (finish u ⟨Agreement.refl u,Target.Grows.same fun _ _ => rfl⟩).finished s hs
  | @more _ u enabled _ _ ih =>
    intro at'
    have same : (group P g r w R W cap).rely u u :=
      ⟨Agreement.refl u,Target.Grows.same fun _ _ => rfl⟩
    obtain ⟨⟨t,a⟩,z,ha,hz⟩ := enabled u same
    have keep := Next.keeps (P := P) hz (Nat.lt_of_le_of_lt ha.2 hr) at'
    have fin := ih u same (t,a) z ha hz (keep ▸ at')
    rwa [keep] at fin

/-- A complete run stays complete at any larger rank. A rendezvous above
the old rank would leave its caller waiting, contradicting termination. -/
theorem Run.promote {r' : ℕ} (h : Run P g r w cap result R W x N) (le : r ≤ r') :
    Run P g r' w cap result R W x N := by
  obtain ⟨k,run⟩ := h
  refine ⟨k,fun u eq init => (run u eq init).enlargeRun (E := group P g r' w R W cap) rfl
    (fun _ a => ⟨a.1,le_trans a.2 le⟩) ?_ (fun _ _ => id)
    (fun _ _ _ a b => ⟨a.1.trans b.1,a.2.trans b.2⟩) (fun _ _ _ => id)⟩
  rintro m v left ⟨s,b⟩ z ⟨hs,_⟩ hz
  refine ⟨hs,?_⟩
  change level b ≤ r
  by_contra! bad
  cases b with
  | single => exact Nat.not_lt_zero _ bad
  | meet sc =>
    have here := (hz.2.1 s (part_self _ _ _)).2.1
    exact Waiting.no_move (P := P) (r := level (.meet sc))
      (.inl (Outcome.waits left hs bad here).1) le_rfl hz

end Maximum

end PtxSym.Block
