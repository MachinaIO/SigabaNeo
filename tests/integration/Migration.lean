import ExampleProject.Result

/-!
A synthetic port of two proofs previously compiled in separate environments under the
same name. Both propositions come from the same reviewed example. A third theorem
assembles them. Only the last theorem supplies both arguments.
-/

namespace ExampleProject.Migration

open SigabaNeo

abbrev A := Spec Fixed Fixed.registry result.data
abbrev B := result.data.Valid (Registry.initial Fixed.assumptions)

theorem Requirements.established : A := result.1
theorem Eligibility.initial : B := result.2

-- Spell out the original choices. Lean contracts a record consisting entirely
-- of projections to an alias, which is not a fresh submission constructor.
noncomputable def pending.data : Submission Fixed Fixed.registry where
  uses := []
  impl := SigabaNeo.DSL.Tests.idleImpl 0
  deps := result.data.deps
  cost := result.data.cost

def pending.target : Prop := Submission.Goal Fixed Fixed.assumptions pending.data

theorem pending : A → B → pending.target := fun a b ↦ ⟨a, b⟩

noncomputable def complete.data : Submission Fixed Fixed.registry where
  uses := []
  impl := SigabaNeo.DSL.Tests.idleImpl 0
  deps := result.data.deps
  cost := result.data.cost

def complete.target : Prop := Submission.Goal Fixed Fixed.assumptions complete.data

theorem complete : complete.target := pending Requirements.established Eligibility.initial

example : complete.data = result.data := rfl
example : complete.target = result.target := rfl

end ExampleProject.Migration
