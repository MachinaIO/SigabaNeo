import SigabaNeo.Trusted.Circuit.Plan

/-! Programs with empty bodies have a canonical circuit consisting of
input and output wiring only. Any computation needs an explicit network. -/
namespace SigabaNeo.Circuit.Direct.Family

def idle : Node → Bool
  | .seq [] => true
  | _ => false

theorem empty_correct {ops : Nat} (g : Implementation)
    (h : g.algorithms.all (fun a => idle (g.body a)) = true) (κ : Nat) (name : String) :
    (empty g κ name).Implements (ops := ops) ⟨g,name,κ⟩ := by
  funext x
  simp only [Plan.interact,Program.runOracle]
  cases ha : g.algorithm? name with
  | none => rfl
  | some a =>
    have hb : g.body a = .seq [] := by
      have t := List.all_eq_true.mp h a (List.mem_of_find?_eq_some ha)
      unfold idle at t
      split at t <;> simp_all only [Bool.false_eq_true]
    simp only [Plan.run,Implementation.run,ha,hb,Node.run.eq_2,Node.runAll]
    rfl

end SigabaNeo.Circuit.Direct.Family
