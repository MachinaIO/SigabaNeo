import PE.ExpLUT.Practical.IR.Graph

/-! Typed execution and replacement of primitive implementations. This file has no Mathlib dependency. -/
namespace ExpLUTIR
set_option autoImplicit false
variable {Γ : List Ty} {V : Ty → Type} {t u : Ty}

/-- The meaning of a pair is required to have exactly the two declared
components. A backend defines the denotations of all non-product leaves. -/
structure Model where
  leaf : Ty → Type

def Model.Value (m : Model) : Ty → Type
  | .pair a b => m.Value a × m.Value b
  | .unit => Unit
  | t => m.leaf t

abbrev Env (V : Ty → Type) (Γ : List Ty) := {t : Ty} → Handle Γ t → V t

def Env.push (ρ : Env V Γ) (v : V t) : Env V (t :: Γ)
  | _, .here => v
  | _, .prev h => ρ h

def Env.one (v : V t) : Env V [t]
  | _, .here => v
  | _, .prev h => nomatch h

variable {m : Model}

def Expr.eval (ρ : Env m.Value Γ) {t : Ty} : Expr Γ t → m.Value t
  | .unit => ()
  | .var h => ρ h
  | .pair x y => (x.eval ρ, y.eval ρ)
  | .fst x => (x.eval ρ).1
  | .snd x => (x.eval ρ).2

abbrev Interpreter (m : Model) :=
  (op : Op) → m.Value op.dom → Option (m.Value op.cod)

/-- Each bound node runs once. All downstream references read the
published value. A failed instruction stops the current stage. -/
def Graph.run (exec : Interpreter m) {Γ : List Ty} : Graph Γ t → Env m.Value Γ → Option (m.Value t)
  | .ret x, ρ => some (x.eval ρ)
  | .bind o x k, ρ => (exec o (x.eval ρ)).bind fun v => k.run exec (Env.push ρ v)

def call {s : Stage} (exec : Interpreter m) (g : Body s) (v : m.Value s.input) :=
  g.run exec (Env.one v)

/-- Replacing a backend only requires correctness on operations
actually present in the graph, including failure on the same inputs. -/
theorem Graph.congr (a b : Interpreter m) (g : Graph Γ t) (ρ : Env m.Value Γ)
    (agree : ∀ o ∈ g.ops, ∀ x, a o x = b o x) :
    g.run a ρ = g.run b ρ := by
  induction g with
  | ret => rfl
  | bind o e k ih =>
    simp only [Graph.run, agree o (by simp [ops])]
    apply congrArg (Option.bind _)
    funext x
    exact ih _ fun op h => agree op (by simp [ops,h])

end ExpLUTIR
