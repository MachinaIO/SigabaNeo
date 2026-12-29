import SigabaNeoStd.Circuit.Bridge.ToCircuit

/-! Exact machine and circuit translations at a fixed typed interface. -/
namespace SigabaNeo.Fixed

variable {Γ Δ : List Ty} {t u : Ty}

private theorem finiteVal (t : Ty) : Finite (Val t) := by
  refine Finite.of_injective (fun v : Val t ↦ v.data.toFin) ?_
  intro x y h
  exact congrArg Val.mk (congrArg BitVec.ofFin h)

private theorem finiteEnv (Γ : List Ty) : Finite (Env Γ) := by
  induction Γ with
  | nil =>
    apply Finite.of_surjective (fun _ : Unit ↦ (Bundle.nil : Env []))
    intro ρ
    cases ρ
    exact ⟨(), rfl⟩
  | cons t Γ ih =>
    let _ := finiteVal t
    let _ := ih
    apply Finite.of_surjective (fun x : Val t × Env Γ ↦ Bundle.cons x.1 x.2)
    intro ρ
    cases ρ with
    | cons x xs => exact ⟨(x, xs), rfl⟩

theorem Circuit.toMachine (g : Circuit Γ Δ) :
    ∃ m : Machine Γ Δ, m.law = g.law ∧
      ∃ h : m.coins = g.coins, ∀ x r, m.output x r = g.run x ((BitVec.ofFin r).cast h) := by
  let _ := finiteEnv Γ
  obtain ⟨c, k, S, hS, tm, hc⟩ := Turing.MultiTapeTM.computableInTimeAndSpace_of_finite
    (encIn := inputCode Γ g.coins) (encOut := outputCode Δ) (Function.uncurry g.output)
  exact ⟨⟨g.coins, g.output, k, S, hS, tm, c, 0, hc⟩, rfl, rfl, fun _ _ ↦ rfl⟩

end SigabaNeo.Fixed
