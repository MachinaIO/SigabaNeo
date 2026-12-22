import PE.ExpLUT.Practical.IR.Trace

/-! Proof interface for changing the representation of all graph values at once. -/
namespace ExpLUTIR
set_option autoImplicit false

variable {Γ : List Ty} {t : Ty} {a b : Model}

/-- An implementation chooses its physical representation at leaves.
Unit and pair wires use the structural lifting, including projections. -/
structure Represents (a b : Model) where
  atType (t : Ty) : a.Value t → b.Value t → Prop
  unit : atType .unit () ()
  pair {t u : Ty} (x : a.Value (t ⊠ₑ u)) (y : b.Value (t ⊠ₑ u)) :
    atType (t ⊠ₑ u) x y ↔ atType t x.1 y.1 ∧ atType u x.2 y.2

def Matches (r : Represents a b) (ρ : Env a.Value Γ) (σ : Env b.Value Γ) : Prop :=
  ∀ {u : Ty} (h : Handle Γ u), r.atType u (ρ h) (σ h)

variable {r : Represents a b} {ρ : Env a.Value Γ} {σ : Env b.Value Γ}

theorem Expr.related (e : Expr Γ t) (h : Matches r ρ σ) :
    r.atType t (e.eval ρ) (e.eval σ) := by
  induction e with
  | unit => exact r.unit
  | var x => exact h x
  | pair _ _ ih jh => exact (r.pair _ _).mpr ⟨ih,jh⟩
  | fst _ ih => exact ((r.pair _ _).mp ih).1
  | snd _ ih => exact ((r.pair _ _).mp ih).2

theorem Matches.push (h : Matches r ρ σ) {x : a.Value t} {y : b.Value t}
    (hw : r.atType t x y) : Matches r (Env.push ρ x) (Env.push σ y) := by
  intro u i
  cases i with
  | here => exact hw
  | prev k => exact h k

def Refines (r : Represents a b) (f : Interpreter a) (g : Interpreter b) (op : Op) : Prop :=
  ∀ x y, r.atType op.dom x y → Option.Rel (r.atType op.cod) (f op x) (g op y)

/-- A per-op simulation suffices. Both interpretations must stop on
the same operation, even when the return value is absent. -/
theorem Graph.simulation (p : Graph Γ t) (f : Interpreter a) (g : Interpreter b)
    (h : Matches r ρ σ) (ok : ∀ op ∈ p.ops, Refines r f g op) :
    (p.trace f ρ).1 = (p.trace g σ).1 ∧
    Option.Rel (r.atType t) (p.run f ρ) (p.run g σ) := by
  induction p with
  | ret e => exact ⟨rfl,.some (e.related h)⟩
  | bind o e k ih =>
    have hr := ok o (by simp [ops]) _ _ (e.related h)
    rw [trace,trace,run,run]
    cases ha : f o (e.eval ρ) <;> cases hb : g o (e.eval σ) <;>
      rw [ha,hb] at hr <;> cases hr
    · exact ⟨rfl,.none⟩
    · rename_i hv
      have next := ih (h.push hv) (fun op ho => ok op (by simp [ops,ho]))
      exact ⟨congrArg (o :: ·) next.1,next.2⟩

theorem call_refines {s : Stage} (p : Body s) (f : Interpreter a) (g : Interpreter b)
    {x : a.Value s.input} {y : b.Value s.input} (h : r.atType s.input x y)
    (ok : ∀ op ∈ p.ops, Refines r f g op) :
    Option.Rel (r.atType s.output) (call (s:=s) f p x) (call (s:=s) g p y) := by
  have ctx : Matches r (Env.one x) (Env.one y) := by
    intro u i
    cases i with
    | here => exact h
    | prev t => cases t
  exact (p.simulation f g ctx ok).2

end ExpLUTIR
