import SigabaNeo.Trusted.Paper.Alphabet
import CslibFrontier.Probability.Product
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Cslib.Probability.PMF

/-!
# Draws with a fixed, readable schedule

The indices record the printed steps. Bind may depend on an earlier value, but the
remaining schedule is the same for every outcome. Products use the actual finite product
law. Names of spaces and primitive measures are interpreted by the displayed definitions.
-/

namespace SigabaNeo.Paper

open Cslib

abbrev Word := List Bool
abbrev OracleAt (channels : ℕ) (σ : Type) := Fin channels × Word → StateT σ PMF Word

/-- Indices are part of the fixed notation. For nested products, retain the axes in
outermost-first order. The actual product law always uses the corresponding Lean type. -/
def Formula.productLaw (f : Formula) (axis : Symbol) : Formula :=
  match f with
  | .binary .power base dims => .binary .power base (.binary .times (.atom axis) dims)
  | _ => .binary .power f (.atom axis)

/-- The domain of a uniform draw, a named measure, or one actual oracle query. -/
inductive Source : Formula → Type → Type 1 where
  | named {α : Type} (name : Symbol) (law : PMF α) : Source (.atom name) α
  | uniform (space : Symbol) (α : Type) [Fintype α] [Nonempty α] :
      Source (.unary .uniform (.atom space)) α
  | box {α : Type} (space : Symbol) (s : Finset α) (h : s.Nonempty) :
      Source (.unary .uniform (.atom space)) α
  | iid {f : Formula} {α : Type} [Finite α] (ι : Type) [Fintype ι] (axis : Symbol) (base : Source f α) :
      Source (f.productLaw axis) (ι → α)
  | query {n : ℕ} {σ : Type} (oracle : OracleAt (n + 1) σ) (state : σ)
      (name : Symbol) (input : Word) :
      Source (.binary .app (.atom .hash) (.atom name)) (Word × σ)
  /-- Interpret a single query as a matrix. Only the reply is decoded, never the state. -/
  | unpack {name : Symbol} {α σ : Type} (decode : Word → α)
      (source : Source (.binary .app (.atom .hash) (.atom name)) (Word × σ)) :
      Source (.binary .app (.atom .matrixHash) (.atom name)) (α × σ)

noncomputable def Source.law {f : Formula} {α : Type} : Source f α → PMF α
  | .named _ μ => μ
  | @Source.uniform _ t _ _ => Cslib.Probability.PMF.uniformOfFintype t
  | .box _ s h => Cslib.Probability.PMF.uniformOfFinset s h
  | @Source.iid _ _ _ ι _ _ p => Cslib.Probability.PMF.pi fun _ : ι ↦ p.law
  | .query oracle state _ input => oracle (0, input) state
  | .unpack decode source => source.law.map fun reply ↦ (decode reply.1, reply.2)

abbrev Draws := List (Symbol × Formula)

/-- A dependent sequence of draws followed by a deterministic packing function.
The schedule is an index, so neither the argument nor the randomness can change it. -/
inductive Sampler : Draws → Type → Type 1 where
  | pure {α : Type} (x : α) : Sampler [] α
  | take {α β : Type} {f : Formula} {rest : Draws} (name : Symbol) (p : Source f α)
      (next : α → Sampler rest β) : Sampler ((name, f) :: rest) β
  | last {α β : Type} {f : Formula} (name : Symbol) (p : Source f α)
      (pack : α → β) : Sampler [(name, f)] β

noncomputable def Sampler.run {steps : Draws} {α : Type} : Sampler steps α → PMF α
  | .pure x => PMF.pure x
  | .take _ p next => p.law.bind fun a ↦ (next a).run
  | .last _ p pack => p.law.map pack

end SigabaNeo.Paper
