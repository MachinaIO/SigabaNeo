import SigabaNeo.Trusted.Program

/-! # Output shapes for arbitrary component inputs and coins -/

namespace SigabaNeo.Circuit

/-- The outputs of a Component at the parameters `pv` have the shapes of its output ports, whatever the
inputs and the coins. -/
def OutShape (component : Component) (pv : List ℕ) : Prop :=
  ∀ xs cs, component.Shaped pv component.outputs (component.meaning pv xs cs)

/-- One output port of `count` elements below `2 ^ w`. -/
theorem outShape_one (component : Component) (pv : List ℕ) (p : Port) (hp : component.outputs = [p])
    (Y : List (List ℕ) → List Bool → List ℕ) (hY : ∀ xs cs, component.meaning pv xs cs = [Y xs cs])
    (hl : ∀ xs cs, (Y xs cs).length = p.count.eval 0 (component.env pv))
    (hw : ∀ xs cs, ∀ y ∈ Y xs cs, y < 2 ^ p.width.eval 0 (component.env pv)) : OutShape component pv := by
  intro xs cs
  unfold Component.Shaped
  rw [hY, hp]
  refine ⟨rfl, ?_⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, forall_eq]
  exact ⟨hl xs cs, hw xs cs⟩

end SigabaNeo.Circuit
