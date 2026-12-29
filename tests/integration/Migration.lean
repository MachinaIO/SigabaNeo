import ExampleProject.EchoIdentity

/-!
A synthetic port of two proofs previously compiled in separate environments under the
same name. Both propositions come from the same reviewed example. A third theorem
assembles them. Only the last theorem supplies both arguments.
-/

namespace ExampleProject.Migration

open SigabaNeo

abbrev A := Spec Fixed Fixed.registry EchoIdentity.data
abbrev B := EchoIdentity.data.Valid (Registry.initial Fixed.assumptions)

theorem Requirements.established : A := EchoIdentity.1
theorem Eligibility.initial : B := EchoIdentity.2

-- Spell out the original choices. Lean contracts a record consisting entirely
-- of projections to an alias, which is not a fresh submission constructor.
noncomputable def pending.data : Submission Fixed Fixed.registry where
  uses := []
  «circuit» := SigabaNeo.DSL.Tests.idleCircuit
  deps := EchoIdentity.data.deps
  controllers := EchoIdentity.data.controllers

def pending.target : Prop := Submission.Goal Fixed Fixed.assumptions pending.data

theorem pending : A → B → pending.target := fun a b ↦ ⟨a, b⟩

noncomputable def complete.data : Submission Fixed Fixed.registry where
  uses := []
  «circuit» := SigabaNeo.DSL.Tests.idleCircuit
  deps := EchoIdentity.data.deps
  controllers := EchoIdentity.data.controllers

def complete.target : Prop := Submission.Goal Fixed Fixed.assumptions complete.data

theorem complete : complete.target := pending Requirements.established Eligibility.initial

example : complete.data = EchoIdentity.data := rfl
example : complete.target = EchoIdentity.target := rfl

end ExampleProject.Migration
