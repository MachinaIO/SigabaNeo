import SigabaNeo.Trusted.Paper.Term
import SigabaNeo.Trusted.Graph.Graph

/-!
# Equations for the parameters of a construction

Each right-hand side is a typed term over κ and previously introduced quantities.
A size refers to the selected graph. A derived quantity, such as the modulus of the
coefficient ring, names the actual Lean function in the reviewed parameter declaration.
-/

namespace SigabaNeo.Paper

open Graph

inductive Quantity (g : Implementation) where
  | size (label : String) (present : label ∈ g.sizes.map Prod.fst)
  | derived (value : ℕ → ℕ)

variable {g : Implementation}

def Quantity.value : Quantity g → ℕ → ℕ
  | .size label _, κ => g.sizeEnv κ label
  | .derived f, κ => f κ

set_option genSizeOf false in
/-- A dependent list of equations. Every following line sees the exact values of all
previous lines, and must prove its own equality at every security parameter. -/
inductive Parameters (g : Implementation) : (Γ : Scope) → (ℕ → Values Γ) → Type 1 where
  | done {Γ : Scope} {env : ℕ → Values Γ} : Parameters g Γ env
  /-- A fixed positive graph size can be opaque to proofs. A value observed by running
  the reporter is not a premise of the construction. -/
  | fixed {Γ : Scope} {env : ℕ → Values Γ} (key : Symbol) (label : String)
      (present : label ∈ g.sizes.map Prod.fst)
      (sound : ∀ κ, g.sizeEnv κ label = g.sizeEnv 0 label ∧ 0 < g.sizeEnv κ label)
      (rest : Parameters g ((key, ℕ) :: Γ) (fun κ ↦ (g.sizeEnv κ label, env κ))) :
      Parameters g Γ env
  | bind {Γ : Scope} {env : ℕ → Values Γ} (key : Symbol) (source : Quantity g) (rhs : Term Γ ℕ)
      (sound : ∀ κ, source.value κ = rhs.eval (env κ))
      (rest : Parameters g ((key, ℕ) :: Γ) (fun κ ↦ (source.value κ, env κ))) :
      Parameters g Γ env

variable {Γ : Scope} {env : ℕ → Values Γ}

def Parameters.rows {Γ : Scope} {env : ℕ → Values Γ} : Parameters g Γ env → List (Symbol × Formula)
  | .done => []
  | .fixed key _ _ _ rest => (key, .binary .member (.atom key) (.atom .positiveNat)) :: rest.rows
  | .bind key _ rhs _ rest => (key, .binary .equal (.atom key) rhs.formula) :: rest.rows

def Parameters.formulas (p : Parameters g Γ env) : List Formula :=
  p.rows.map Prod.snd

def Parameters.Sound {Γ : Scope} {env : ℕ → Values Γ} : Parameters g Γ env → Prop
  | .done => True
  | .fixed _ label _ _ rest =>
    (∀ κ, g.sizeEnv κ label = g.sizeEnv 0 label ∧ 0 < g.sizeEnv κ label) ∧ rest.Sound
  | @Parameters.bind _ _ vals _ source rhs _ rest =>
    (∀ κ, source.value κ = rhs.eval (vals κ)) ∧ rest.Sound

theorem Parameters.certified (p : Parameters g Γ env) :
    (p.formulas.map Formula.latex).mapM Formula.parse = some p.formulas ∧ p.Sound := by
  constructor
  · generalize p.formulas = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [Formula.latex_roundtrip, ih]
  · induction p with
    | done => exact True.intro
    | fixed _ _ _ h _ ih | bind _ _ _ h _ ih => exact ⟨h, ih⟩

def Parameters.fixedSizes {Γ : Scope} {env : ℕ → Values Γ} :
    Parameters g Γ env → List (String × Symbol)
  | .done => []
  | .fixed key label _ _ rest => (label, key) :: rest.fixedSizes
  | .bind _ _ _ _ rest => rest.fixedSizes

abbrev Header (g : Implementation) :=
  Parameters g [(.kappa, ℕ)] (fun κ ↦ (κ, ()))

def Header.equations (p : Header g) : List Formula := p.formulas

def Header.fixedSizes (p : Header g) : List (String × Symbol) := Parameters.fixedSizes p

def Header.valid (p : Header g) : Bool :=
  decide (Symbol.kappa :: p.rows.map Prod.fst).Nodup &&
    (p.rows.all fun entry ↦ !entry.1.numeral)

end SigabaNeo.Paper
