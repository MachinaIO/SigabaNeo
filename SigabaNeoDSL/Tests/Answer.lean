import SigabaNeoDSL.Tests.Task

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-- The test primitive has two trivial requirements: a circuit whose algorithm does nothing. -/
def idleCircuit : Circuit.Implementation where
  name := "idle"
  buffers := []
  algorithms := [{ name := "Echo", inputs := [], outputs := [], body := .seq [] }]

sigaba submission Answer : Task where
  Msg := Bits
  implementation := idleCircuit
  nandCosts := [("Echo", 0)]
  oracles := [Short]
  Other assumes B, A (shape := 1) at size κ with growth(2 ^ κ)
  Simple assumes nothing
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

example : Answer.data.deps .Simple = [] := rfl
example : Answer.data.uses = [(⟨1, by decide⟩ : Fin 2)] := rfl
example : Answer.data.deps .Other =
    [Task.premise.B () size(κ) growth(2 ^ κ), Task.premise.A 1 size(κ) growth(2 ^ κ)] := rfl
example : DSL.Spec Answer.data := Answer.1

/-- The initial proof persists even if a later schedule no longer covers B. -/
example : ¬ Answer.data.Valid (fun _ _ => growth(κ ^ 2)) := by
  intro valid
  have h := valid .Other (Task.premise.B () size(κ) growth(2 ^ κ)) (List.mem_cons_self ..)
  exact (show ¬ (growth(κ ^ 2)).covers size(κ) growth(2 ^ κ) by decide +kernel) h

end SigabaNeo.DSL.Tests
