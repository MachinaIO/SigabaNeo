import SigabaNeo.Trusted.Primitive
import SigabaNeo.Trusted.Paper.Parameters
import SigabaNeo.Trusted.Paper.Sampling

/-!
# Mathematical presentations indexed by the implementation

A model declares the input encoding, the joint sample space, a single interpretation of the
named symbols and the output packing. All of these are reviewable mathematical definitions.
Only the typed calculation produces the equations. The run law concerns its *packed result*,
including the oracle state for an interactive algorithm. The index start and the domain of
arguments are explicit. No claim is made about other encodings.
-/

namespace SigabaNeo.Paper

open Cslib Graph

/-- This is the entire data used in the mathematical body. No free-form text is accepted. -/
structure Layout where
  inputs : List Symbol
  rows : List (Symbol × Formula)
  outputs : List Symbol
  draws : Draws := []
  arguments : List Formula := []
  deriving Inhabited, Repr, DecidableEq

def Layout.samples (v : Layout) : List Formula :=
  v.draws.map fun (key, rhs) ↦
    match rhs with
    | .unary .uniform space => .binary .uniformDraw (.atom key) space
    | dist => .binary .draw (.atom key) dist

/-- A pointwise equation introduces the indices on its left, as in a construction. -/
def Layout.equations (v : Layout) : List Formula :=
  v.rows.map fun (key, rhs) ↦
    match rhs with
    | .binary .family indices body => .binary .assign (.binary .index (.atom key) indices) body
    | body => .binary .assign (.atom key) body

/-- The machine-readable part of the document. Slot declarations appear in the appendix. -/
def Layout.formulas (v : Layout) : List Formula :=
  v.arguments ++ v.samples ++ v.equations ++ v.outputs.map Formula.atom ++ v.inputs.map Formula.atom

def Layout.valid (v : Layout) : Bool :=
  let names := v.inputs ++ v.rows.map Prod.fst
  let drawn := v.draws.map Prod.fst
  !v.arguments.isEmpty && !v.outputs.isEmpty && names.Nodup && drawn.Nodup &&
    (v.rows.map Prod.fst).all (fun key ↦ !drawn.contains key) &&
    !(names ++ drawn).any Symbol.numeral

/-- The exact formula strings used in the document have no alternative parse. -/
theorem Layout.readback (v : Layout) :
    (v.formulas.map Formula.latex).mapM Formula.parse = some v.formulas := by
  generalize v.formulas = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Formula.latex_roundtrip, ih]

/-- A port may introduce a component or name the fields of a key or ciphertext. -/
inductive Argument where
  | name (key : Symbol)
  | alias (key value : Symbol)
  | pair (key left right : Symbol)

def Argument.formula : Argument → Formula
  | .name key => .atom key
  | .alias key val => .binary .equal (.atom key) (.atom val)
  | .pair key left right => .binary .equal (.atom key) (.binary .pair (.atom left) (.atom right))

/-- Label and encode each actual port together. A framed call always includes the
problem's parameter word. Other algorithms can take a single unframed word. -/
inductive Arguments (α : Type) where
  | framed (parameter : Word) (fields : List (Argument × (α → Word)))
  | bare (key : Symbol) (get : α → Word)

def Arguments.encode {α : Type} : Arguments α → α → Word
  | .framed param fields, x => encodeTuple (param :: fields.map fun field ↦ field.2 x)
  | .bare _ get, x => get x

def Arguments.formulas {α : Type} : Arguments α → List Formula
  | .framed _ [] => [.atom .security]
  | .framed _ fields => fields.map (Argument.formula ∘ Prod.fst)
  | .bare name _ => [.atom name]

/-- A mathematical interface at one size. An input and a joint draw determine all bindings.
The packer has access only to the result of the calculation. -/
structure Model where
  Input : Type
  Draw : Type
  ctx : Scope
  Result : Type
  arguments : Arguments Input
  bind : Input → Draw → Values ctx
  body : Calculation ctx Result
  pack : Result → Word

def Model.input (m : Model) : m.Input → Word := m.arguments.encode

def Model.layout (m : Model) : Layout :=
  ⟨m.ctx.map Prod.fst, m.body.rows, m.body.outputs, [], m.arguments.formulas⟩

noncomputable def Model.output (m : Model) (arg : m.Input) (coins : m.Draw) : Word :=
  m.pack (m.body.eval (m.bind arg coins))

/-- Some mathematical domains, such as branching programs with a last layer, start at one. -/
inductive Start where
  | all | positive
  deriving Inhabited, Repr, DecidableEq

def Start.index : Start → ℕ → ℕ
  | .all, n => n
  | .positive, n => n + 1

/-- The two forms of the equality are fixed by the framework. A presentation cannot
select a different graph, hide a conditional theorem, or substitute its own proposition. -/
inductive Law (g : Implementation) (name : String) (start : Start) (m : ℕ → Model) :
    ℕ → Type 1 where
  | closed {steps : Draws} (draw : ∀ n, (m n).Input → Sampler steps (m n).Draw)
      (sound : ∀ n arg,
        (⟨g, name, start.index n⟩ : Program).run ((m n).input arg) =
          (draw n arg).run.map ((m n).output arg)) : Law g name start m 0
  | interactive {ops : ℕ} {steps : Draws}
      (draw : ∀ n, (m n).Input → {σ : Type} → OracleAt ops σ → σ → Sampler steps ((m n).Draw × σ))
      (sound : ∀ n arg {σ : Type} (oracle : OracleAt ops σ) (state : σ),
        (⟨g, name, start.index n⟩ : Program ops).runWith oracle ((m n).input arg) state =
          (draw n arg oracle state).run.map fun v ↦ ((m n).output arg v.1, v.2)) :
      Law g name start m ops

variable {graph : Implementation} {name : String} {start : Start} {model : ℕ → Model}
  {channels : ℕ}

def Law.steps : Law graph name start model channels → Draws
  | .closed (steps := steps) _ _ => steps
  | .interactive (steps := steps) _ _ => steps

/-- The full execution statement retained by an arbitrary page. -/
def Law.Sound : Law graph name start model channels → Prop
  | .closed draw _ => ∀ n arg,
      (⟨graph, name, start.index n⟩ : Program).run ((model n).input arg) =
        (draw n arg).run.map ((model n).output arg)
  | .interactive (ops := ops) draw _ => ∀ n arg {σ : Type} (oracle : OracleAt ops σ) (state : σ),
      (⟨graph, name, start.index n⟩ : Program ops).runWith oracle ((model n).input arg) state =
        (draw n arg oracle state).run.map fun v ↦ ((model n).output arg v.1, v.2)

theorem Law.sound (proof : Law graph name start model channels) : proof.Sound := by
  cases proof with
  | closed _ h => exact h
  | interactive _ h => exact h

/-- A single layout must work at every size. Its symbols cannot be rebound, and its
calculation has to agree with the program on the declared input domain. -/
structure Page (g : Implementation) (ops : ℕ) where
  algorithm : String
  start : Start := .all
  model : ℕ → Model
  inhabited : ∀ n, Nonempty (model n).Input
  law : Law g algorithm start model ops
  stable : ∀ n, (model n).layout = (model 0).layout
  valid : ({ (model 0).layout with draws := law.steps } : Layout).valid = true

variable {g : Implementation} {ops : ℕ}

def Page.atIndex (p : Page g ops) (n : ℕ) : Layout :=
  { (p.model n).layout with draws := p.law.steps }

def Page.layout (p : Page g ops) : Layout := p.atIndex 0

theorem Page.readback (p : Page g ops) (n : ℕ) :
    (p.layout.formulas.map Formula.latex).mapM Formula.parse =
      some (p.atIndex n).formulas := by
  unfold Page.atIndex
  rw [p.stable n]
  exact p.layout.readback

/-- Connect each printed formula, including every draw and returned component, to the
typed computation whose joint execution law is part of the page. -/
theorem Page.certified (p : Page g ops) (n : ℕ) :
    (p.layout.formulas.map Formula.latex).mapM Formula.parse = some (p.atIndex n).formulas ∧
    p.law.Sound := ⟨p.readback n, p.law.sound⟩

/-- Exact pseudocode is always available. A mathematical presentation covers the complete
ordered algorithm list, including auxiliary algorithms. The two modes are visibly distinct. -/
inductive Book (g : Implementation) (ops : ℕ) where
  | trace
  | equations (parameters : Header g) (valid : Header.valid parameters = true)
      (pages : List (Page g ops))
      (covers : pages.map Page.algorithm = g.algorithms.map Algorithm.name)

def Book.pages : Book g ops → List (Page g ops)
  | .trace => []
  | .equations _ _ ps _ => ps

end SigabaNeo.Paper
