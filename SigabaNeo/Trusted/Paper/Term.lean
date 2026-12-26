import SigabaNeo.Trusted.Paper.Codec
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.VecNotation

/-!
# Typed expressions over named, typed slots

Slot values are supplied once by the model of a graph algorithm. A term cannot supply its own
value, evaluator, spelling or TeX. The same slot cannot denote two values in a calculation.
Matrices use their actual row and column types, including non-numeric index types.
-/

namespace SigabaNeo.Paper

open Matrix

abbrev Scope := List (Symbol × Type)

/-- A context of variables and their values. Earlier entries name the innermost bindings. -/
def Values : Scope → Type
  | [] => Unit
  | (_, α) :: rest => α × Values rest

def slotType : Scope → Symbol → Type
  | [], _ => Unit
  | (key, α) :: rest, name => if key = name then α else slotType rest name

def lookup : (ctx : Scope) → Values ctx → (name : Symbol) → slotType ctx name
  | [], _, _ => ()
  | (key, _) :: rest, env, name => by
    rw [slotType]
    split
    · exact env.1
    · exact lookup rest env.2 name

/-- The term language of a paper. Every variable is bound. Arbitrary named functions are
part of the explicit input environment, never an anonymous callback attached to a formula. -/
inductive Term : Scope → Type → Type 1 where
  | ref {Γ} (name : Symbol) (bound : name ∈ Γ.map Prod.fst) : Term Γ (slotType Γ name)
  | nat {Γ : Scope} (n : ℕ) : Term Γ ℕ
  | clog {Γ : Scope} (x : Term Γ ℕ) : Term Γ ℕ
  | zero {Γ : Scope} {α : Type} [Zero α] : Term Γ α
  | one {Γ : Scope} {α : Type} [One α] : Term Γ α
  | neg {Γ : Scope} {α : Type} [Neg α] (x : Term Γ α) : Term Γ α
  | add {Γ : Scope} {α : Type} [Add α] (x y : Term Γ α) : Term Γ α
  | sub {Γ : Scope} {α : Type} [Sub α] (x y : Term Γ α) : Term Γ α
  | mul {Γ : Scope} {α : Type} [Mul α] (x y : Term Γ α) : Term Γ α
  | scale {Γ : Scope} {α β : Type} [SMul α β] (x : Term Γ α) (y : Term Γ β) : Term Γ β
  | pow {Γ : Scope} {α : Type} [Pow α ℕ] (x : Term Γ α) (y : Term Γ ℕ) : Term Γ α
  | transpose {Γ : Scope} {ι ν R : Type} (x : Term Γ (Matrix ι ν R)) : Term Γ (Matrix ν ι R)
  | vecMat {Γ : Scope} {ι ν R : Type} [Fintype ι] [NonUnitalNonAssocSemiring R]
      (x : Term Γ (ι → R)) (y : Term Γ (Matrix ι ν R)) : Term Γ (ν → R)
  | matVec {Γ : Scope} {ι ν R : Type} [Fintype ν] [NonUnitalNonAssocSemiring R]
      (x : Term Γ (Matrix ι ν R)) (y : Term Γ (ν → R)) : Term Γ (ι → R)
  | dot {Γ : Scope} {ι R : Type} [Fintype ι] [NonUnitalNonAssocSemiring R]
      (x y : Term Γ (ι → R)) : Term Γ R
  | vec₂ {Γ : Scope} {α : Type} (x y : Term Γ α) : Term Γ (Fin 2 → α)
  | pair {Γ : Scope} {α β : Type} (x : Term Γ α) (y : Term Γ β) : Term Γ (α × β)
  | fst {Γ : Scope} {α β : Type} (x : Term Γ (α × β)) : Term Γ α
  | snd {Γ : Scope} {α β : Type} (x : Term Γ (α × β)) : Term Γ β
  | app {Γ : Scope} {α β : Type} (f : Term Γ (α → β)) (x : Term Γ α) : Term Γ β
  | atIndex {Γ : Scope} {ι α : Type} (f : Term Γ (ι → α)) (x : Term Γ ι) : Term Γ α
  | family {Γ : Scope} {ι α : Type} (key : Symbol) (body : Term ((key, ι) :: Γ) α) : Term Γ (ι → α)
  | sum {Γ : Scope} {ι α : Type} [Fintype ι] [AddCommMonoid α] (key : Symbol)
      (body : Term ((key, ι) :: Γ) α) : Term Γ α
  | columns {Γ : Scope} {ι ν R : Type} (x : Term Γ (ι → R)) (y : Term Γ (ν → R)) : Term Γ (ι ⊕ ν → R)
  | rows {Γ : Scope} {ι R : Type} (x y : Term Γ (ι → R)) : Term Γ (Matrix (Fin 2) ι R)
  | mem {Γ : Scope} {α : Type} [DecidableEq α] (x : Term Γ α) (xs : Term Γ (Finset α)) : Term Γ Bool
  | branch {Γ : Scope} {α : Type} (test : Term Γ Bool) (yes no : Term Γ α) : Term Γ α

namespace Term

variable {Γ : Scope} {α : Type}

/-- Typed reference. The default tactic checks the slot when the context is concrete. -/
abbrev var (name : Symbol) (h : name ∈ Γ.map Prod.fst := by exact of_decide_eq_true rfl) :
    Term Γ (slotType Γ name) := .ref name h

noncomputable def eval {Γ : Scope} {α : Type} : Term Γ α → Values Γ → α
  | .ref n _, env => lookup _ env n
  | .nat n, _ => n
  | .clog x, env => Nat.clog 2 (x.eval env)
  | @Term.zero _ _ _, _ => 0
  | @Term.one _ _ _, _ => 1
  | @Term.neg _ _ _ x, env => -x.eval env
  | @Term.add _ _ _ x y, env => x.eval env + y.eval env
  | @Term.sub _ _ _ x y, env => x.eval env - y.eval env
  | @Term.mul _ _ _ x y, env => x.eval env * y.eval env
  | @Term.scale _ _ _ _ x y, env => x.eval env • y.eval env
  | @Term.pow _ _ _ x y, env => x.eval env ^ y.eval env
  | .transpose x, env => (x.eval env)ᵀ
  | @Term.vecMat _ _ _ _ _ _ x y, env => x.eval env ᵥ* y.eval env
  | @Term.matVec _ _ _ _ _ _ x y, env => x.eval env *ᵥ y.eval env
  | @Term.dot _ _ _ _ _ x y, env => x.eval env ⬝ᵥ y.eval env
  | .vec₂ x y, env => ![x.eval env, y.eval env]
  | .pair x y, env => (x.eval env, y.eval env)
  | .fst x, env => (x.eval env).1
  | .snd x, env => (x.eval env).2
  | .app f x, env => f.eval env (x.eval env)
  | .atIndex f x, env => f.eval env (x.eval env)
  | .family _ body, env => fun idx ↦ body.eval (idx, env)
  | @Term.sum _ _ _ _ _ _ body, env => ∑ idx, body.eval (idx, env)
  | .columns x y, env => Sum.elim (x.eval env) (y.eval env)
  | .rows x y, env => Matrix.of ![x.eval env, y.eval env]
  | @Term.mem _ _ _ x xs, env => decide (x.eval env ∈ xs.eval env)
  | .branch test yes no, env => if test.eval env then yes.eval env else no.eval env

/-- Parentheses are part of the reversible syntax. In particular multiplication of a sum
and subtraction of a difference cannot be read as a differently associated expression. -/
def group (p : Nat) (e : Formula) : Formula :=
  let prec := match e with
    | .binary .otherwise .. | .binary .equal .. | .binary .member .. => 0
    | .binary .add .. | .binary .sub .. | .binary .sum .. => 1
    | .binary .mul .. | .binary .dot .. | .unary .neg .. => 2
    | .binary .power .. | .unary .transpose .. => 3
    | _ => 4
  if prec < p then .unary .parens e else e

/-- Right-associated product types denote tuples. Keep parentheses around a nested left
component, and commas between consecutive components of the same tuple. -/
def tupleTail : Formula → Formula
  | .binary .pair x y => .binary .comma x y
  | y => y

def indexed : Formula → Formula → Formula
  | .binary .index a i, j => .binary .index a (.binary .comma i j)
  | a, i => .binary .index (group 4 a) i

def familyOf : Symbol → Formula → Formula
  | key, .binary .family j f => .binary .family (.binary .comma (.atom key) j) f
  | key, f => .binary .family (.atom key) f

private def digit : Nat → Symbol
  | 0 => .zero | 1 => .one | 2 => .two | 3 => .three | 4 => .four
  | 5 => .five | 6 => .six | 7 => .seven | 8 => .eight | _ => .nine

/-- Distinct argument braces keep a decimal numeral distinct from a product. -/
def numeral (n : Nat) : Formula :=
  if h : n < 10 then .atom (digit n)
  else .binary .decimal (numeral (n / 10)) (.atom (digit (n % 10)))
termination_by n
decreasing_by omega

def formula {Γ : Scope} {α : Type} : Term Γ α → Formula
  | .ref n _ => .atom n
  | .nat n => numeral n
  | .clog x => .unary .clog x.formula
  | @Term.zero _ _ _ => .atom .zero
  | @Term.one _ _ _ => .atom .one
  | @Term.neg _ _ _ x => .unary .neg (group 2 x.formula)
  | @Term.add _ _ _ x y => .binary .add (group 1 x.formula) (group 2 y.formula)
  | @Term.sub _ _ _ x y => .binary .sub (group 1 x.formula) (group 2 y.formula)
  | @Term.mul _ _ _ x y => .binary .mul (group 2 x.formula) (group 3 y.formula)
  | @Term.scale _ _ _ _ x y => .binary .mul (group 2 x.formula) (group 3 y.formula)
  | @Term.pow _ _ _ x y => .binary .power (group 4 x.formula) y.formula
  | .transpose x => .unary .transpose (group 4 x.formula)
  | @Term.vecMat _ _ _ _ _ _ x y => .binary .mul (group 2 x.formula) (group 3 y.formula)
  | @Term.matVec _ _ _ _ _ _ x y => .binary .mul (group 2 x.formula) (group 3 y.formula)
  | @Term.dot _ _ _ _ _ x y => .binary .dot x.formula y.formula
  | .vec₂ x y => .binary .pair x.formula y.formula
  | .pair x y => .binary .pair x.formula (tupleTail y.formula)
  | .fst x => .unary .fst x.formula
  | .snd x => .unary .snd x.formula
  | .app f x => .binary .app (group 4 f.formula) (tupleTail x.formula)
  | .atIndex f x => indexed f.formula x.formula
  | .family n body => familyOf n body.formula
  | @Term.sum _ _ _ _ _ n body => .binary .sum (.atom n) (group 2 body.formula)
  | .columns x y => .binary .columns x.formula y.formula
  | .rows x y => .binary .rows x.formula y.formula
  | @Term.mem _ _ _ x xs => .binary .member x.formula xs.formula
  | .branch test yes no =>
    .binary .otherwise (.binary .whenTrue yes.formula test.formula) no.formula

theorem printed (t : Term Γ α) : Formula.parse t.formula.latex = some t.formula :=
  Formula.latex_roundtrip _

end Term

/-- A calculation returns all its output fields. A local binding extends the context before
the next expression is evaluated. The result type and the equations come from this one tree. -/
inductive Calculation : Scope → Type → Type 1 where
  | output {Γ : Scope} {α : Type} (name : Symbol) (rhs : Term Γ α) : Calculation Γ α
  /-- Return the new binding and make it available to later equations. -/
  | share {Γ : Scope} {α β : Type} (name : Symbol) (rhs : Term Γ α) (body : Calculation ((name, α) :: Γ) β) :
      Calculation Γ (α × β)
  | both {Γ : Scope} {α β : Type} (left : Calculation Γ α) (right : Calculation Γ β) : Calculation Γ (α × β)
  | bind {Γ : Scope} {α β : Type} (name : Symbol) (rhs : Term Γ α) (body : Calculation ((name, α) :: Γ) β) :
      Calculation Γ β

namespace Calculation

variable {Γ : Scope} {α : Type}

noncomputable def eval {Γ : Scope} {α : Type} : Calculation Γ α → Values Γ → α
  | .output _ rhs, env => rhs.eval env
  | .share _ rhs body, env => (rhs.eval env, body.eval (rhs.eval env, env))
  | .both left right, env => (left.eval env, right.eval env)
  | .bind _ rhs body, env => body.eval (rhs.eval env, env)

def rows {Γ : Scope} {α : Type} : Calculation Γ α → List (Symbol × Formula)
  | .output name rhs => [(name, rhs.formula)]
  | .share name rhs body => (name, rhs.formula) :: body.rows
  | .both left right => left.rows ++ right.rows
  | .bind name rhs body => (name, rhs.formula) :: body.rows

/-- Separate returned components from local bindings. -/
def outputs {Γ : Scope} {α : Type} : Calculation Γ α → List Symbol
  | .output name _ => [name]
  | .share name _ body => name :: body.outputs
  | .both left right => left.outputs ++ right.outputs
  | .bind _ _ body => body.outputs

end Calculation

end SigabaNeo.Paper
