import PE.ExpLUT.Practical.IR.Text

/-! Operational traces for successful executions and aborted prefixes. -/
namespace ExpLUTIR
set_option autoImplicit false

variable {Γ : List Ty} {t : Ty} {m : Model}

/-- Includes the first failed operation. A reference is not an instruction
and generates no event. -/
def Graph.trace (a : Interpreter m) {Γ : List Ty} :
    Graph Γ t → Env m.Value Γ → List Op × Option (m.Value t)
  | .ret e, ρ => ([],some (e.eval ρ))
  | .bind o x k, ρ =>
    match a o (x.eval ρ) with
    | none => ([o],none)
    | some v =>
      let next := k.trace a (Env.push ρ v)
      (o :: next.1,next.2)

theorem Graph.traced (g : Graph Γ t) (a : Interpreter m) (ρ : Env m.Value Γ) :
    (g.trace a ρ).2 = g.run a ρ ∧
      (g.trace a ρ).1 <+: g.ops ∧
      ((g.run a ρ).isSome → (g.trace a ρ).1 = g.ops) := by
  induction g with
  | ret => exact ⟨rfl,List.prefix_refl _,fun _ => rfl⟩
  | bind o x k ih =>
    rw [trace,run,ops]
    cases h : a o (x.eval ρ) with
    | none => exact ⟨rfl,⟨k.ops,rfl⟩,fun h => by contradiction⟩
    | some v =>
      obtain ⟨eq,⟨suffix,hf⟩,ok⟩ := ih (Env.push ρ v)
      exact ⟨eq,⟨suffix,congrArg (o :: ·) hf⟩,fun h => congrArg (o :: ·) (ok h)⟩

theorem trace_draws {s : Stage} {l : Listing} {g : Body s}
    (h : validate s l = some g) (a : Interpreter m) (x : m.Value s.input) :
    ((g.trace a (Env.one x)).1.filter fun o => o.owner.isSome).Nodup :=
  (no_redraw h).1.sublist
    (List.Sublist.filter _ (g.traced a (Env.one x)).2.1.sublist)

/-- Count visits to a group of nodes without inspecting implementation
values. Even on an abort the full static bound remains applicable. -/
def work (cost : Op → Nat) (ops : List Op) := (ops.map cost).sum

theorem work_le (g : Graph Γ t) (a : Interpreter m) (ρ : Env m.Value Γ) (cost : Op → Nat) :
    work cost (g.trace a ρ).1 ≤ work cost g.ops := by
  obtain ⟨xs,h⟩ := (g.traced a ρ).2.1
  unfold work
  rw [← h,List.map_append,List.sum_append]
  exact Nat.le_add_right _ _

end ExpLUTIR
