import SigabaNeo.Trusted.Fixed.Machine
import SigabaNeo.Trusted.Paper.Layout

/-! # Fixed circuit submissions

Algorithms and named subcircuits use the same typed calculations. A name annotates
a finite subcircuit. It cannot change its implementation, random tape or charge.
-/

namespace SigabaNeo.Fixed
open Paper

variable {Γ Δ Θ : List Ty} {g : Circuit Γ Δ}

/-- The mathematical interface is derived from the ports, including signedness. -/
def Denote : Ty → Type
  | .bit => Bool
  | .sint _ => Int
  | .uint _ | .bits _ => Nat

def denote {t : Ty} (x : Val t) : Denote t :=
  match t with
  | .bit => x.test
  | .sint _ => x.data.toInt
  | .uint _ | .bits _ => x.data.toNat

def Result : List Ty → Type
  | [] => Unit
  | [t] => Denote t
  | t :: u :: ts => Denote t × Result (u :: ts)

def result {Δ : List Ty} : Env Δ → Result Δ
  | .nil => ()
  | .cons x .nil => denote x
  | .cons x (.cons y ys) => (denote x, result (.cons y ys))

def slots : List Ty → List Symbol → Scope
  | t :: ts, key :: xs => (key, Denote t) :: slots ts xs
  | _, _ => []

def bindInputs {Γ : List Ty} : (x : Env Γ) → (names : List Symbol) → Values (slots Γ names)
  | .cons x xs, _ :: names => (denote x, bindInputs xs names)
  | .nil, _ => ()
  | .cons _ _, [] => ()

def scope (Γ : List Ty) (names : List Symbol) : Nat → Scope
  | 0 => slots Γ names
  | _ + 1 => (.r, Nat) :: slots Γ names

def bindings (x : Env Γ) (names : List Symbol) :
    (n : Nat) → Tape n → Values (scope Γ names n)
  | 0, _ => bindInputs x names
  | _ + 1, r => (r.val, bindInputs x names)

def layout (names : List Symbol) (n : Nat) {ctx : Scope} {α : Type}
    (c : Calculation ctx α) : Layout :=
  { inputs := names
    arguments := if names.isEmpty then [.atom .unit] else names.map Formula.atom
    rows := c.rows
    outputs := c.outputs
    draws := if n = 0 then [] else
      [(.r, .unary .uniform (.binary .power (.atom .two) (Term.numeral n)))] }

/-- The equation is interpreted on the actual inputs and coins. Neither input
binding nor output interpretation can be replaced by a submission callback. -/
structure Page (g : Circuit Γ Δ) where
  name : String
  identifier : name.toList ≠ [] ∧ ∀ c ∈ name.toList, c.isAlpha = true
  args : List Symbol
  arity : args.length = Γ.length
  body : Calculation (scope Γ args g.coins) (Result Δ)
  valid : (layout args g.coins body).valid = true
  fresh : g.coins = 0 ∨ Symbol.r ∉ args := by first | exact .inl rfl | exact .inr (by decide)
  exact : ∀ x r, body.eval (bindings x args g.coins r) = result (g.output x r)

/-- Pointwise correctness implies equality of the full joint output law, without
any independence assumption between output ports. -/
theorem Page.distribution (p : Page g) (x : Env Γ) :
    Fixed.law g.coins (fun r ↦ p.body.eval (bindings x p.args g.coins r)) =
      (g.law x).map result := by
  simp only [p.exact, Circuit.law, Fixed.law, PMF.map_comp, Function.comp_def]

/-- A proof-carrying call tree indexed by its fully expanded circuit. There are no
string lookups, forward declarations, or cycles. -/
inductive Plan : {Γ Δ : List Ty} → Circuit Γ Δ → Type 1 where
  | basic {Γ Δ : List Ty} (g : Circuit Γ Δ) : Plan g
  | call {Γ Δ : List Ty} {g : Circuit Γ Δ} (body : Plan g) (page : Page g) : Plan g
  | seq {Γ Δ Θ : List Ty} {a : Circuit Γ Δ} {b : Circuit Δ Θ} (x : Plan a) (y : Plan b) : Plan (.seq a b)
  | parallel {Γ Δ Θ : List Ty} {a : Circuit Γ Δ} {b : Circuit Γ Θ} (x : Plan a) (y : Plan b) :
      Plan (.parallel a b)
  | loop {Γ : List Ty} {a : Circuit Γ Γ} (n : Nat) (body : Plan a) : Plan (.loop n a)

/-- A reusable named subcircuit. A kernel implementation must refine this very circuit. -/
structure Subcircuit (Γ Δ : List Ty) where
  circuit : Circuit Γ Δ
  body : Plan circuit
  page : Page circuit

def Subcircuit.call (s : Subcircuit Γ Δ) : Plan s.circuit := .call s.body s.page

def Subcircuit.work (s : Subcircuit Γ Δ) := s.circuit.work

def Subcircuit.Refines (s : Subcircuit Γ Δ) := s.circuit.Refines

structure Signature where
  name : String
  inputs : List Ty
  outputs : List Ty
  randomized : Bool

structure Algorithm (s : Signature) extends Subcircuit s.inputs s.outputs where
  named : page.name = s.name
  deterministic : s.randomized = false → circuit.coins = 0

abbrev Family {n : Nat} (sig : Nat → Fin n → Signature) :=
  ∀ k i, Circuit (sig k i).inputs (sig k i).outputs

/-- Problems own the interface, correctness requirement, TM games, and budgets.
The printed specialization does not limit the indices covered by the theorem. -/
structure Problem where
  count : Nat
  positive : 0 < count
  sig : Nat → Fin count → Signature
  preview : Nat
  correct : Family sig → Prop
  sourcePorts : Nat → List Ty
  targetPorts : Nat → List Ty
  assumption : ∀ k, Game (sourcePorts k)
  challenge : Family sig → ∀ k, Game (targetPorts k)
  budget : Nat → ℝ
  loss : Nat → Nat
  budget_nonneg : ∀ k, 0 ≤ budget k
  loss_pos : ∀ k, 0 < loss k

structure Submission (p : Problem) where
  algorithm : ∀ k i, Algorithm (p.sig k i)

def Submission.circuits {p : Problem} (u : Submission p) : Family p.sig :=
  fun k i ↦ (u.algorithm k i).circuit

def Submission.Goal (p : Problem) (u : Submission p) : Prop :=
  p.correct u.circuits ∧ ∀ k,
    Nonempty (Reduction (p.assumption k) (p.challenge u.circuits k) (p.loss k))

theorem Submission.secure {p : Problem} {u : Submission p} (h : Submission.Goal p u)
    (k : Nat) (assumption : (p.assumption k).Hard (p.loss k * p.budget k)) :
    (p.challenge u.circuits k).Hard (p.budget k) := by
  obtain ⟨r⟩ := h.2 k
  exact r.transfer (p.budget_nonneg k) (p.loss_pos k) assumption

end SigabaNeo.Fixed

/-! # Review data for a concrete specialization of a verified family -/
namespace SigabaNeo.Fixed

/-- Only the closed printers below introduce TeX commands. The one user-chosen
name is a checked alphabetic identifier. -/
inductive Token where
  | text (s : String)
  | number (n : Nat)
  | name (s : String)

abbrev Trace := List Token

def Ty.trace (t : Ty) : Trace :=
  let name := match t with
    | .bit => "Bit" | .bits _ => "Bits" | .uint _ => "UInt" | .sint _ => "SInt"
  [.text "\\mathsf{", .text name, .text "}_{", .number t.width, .text "}"]

def ports : List Ty → Trace
  | [] => [.text "1"]
  | [t] => t.trace
  | t :: u :: ts => t.trace ++ [.text "\\times "] ++ ports (u :: ts)

def Ref.index {Γ : List Ty} {t : Ty} : Ref Γ t → Nat
  | .here => 0
  | .prev r => r.index + 1

def application (name : String) (args : List Trace) : Trace :=
  [.text "\\mathsf{", .text name, .text "}("] ++
    (args.intersperse [.text ","]).flatten ++ [.text ")"]

variable {Γ Δ : List Ty} {t : Ty}

def View.trace (n : Nat) {t : Ty} : View Γ t → Trace
  | .wire i => [.text "v_{", .number (n - i.index - 1), .text "}"]
  | .cast (u := u) x _ => application "as" [u.trace, x.trace n]
  | .slice v off len _ => application "slice" [v.trace n, [.number off], [.number len.n]]
  | .concat hi lo => application "concat" [hi.trace n, lo.trace n]
  | .zext x v _ => application "zext" [x.trace n, [.number v.n]]
  | .sext x v _ => application "sext" [x.trace n, [.number v.n]]

def Sources.trace (n : Nat) {A : WireTy} : Sources Γ A → Trace
  | .word v => v.trace n
  | .bit v => v.trace n
  | .pair a b => application "Pair" [a.trace n, b.trace n]

def Net.trace {A B : WireTy} : Net A B → Trace
  | .id => application "Id" []
  | .fst => application "First" []
  | .snd => application "Second" []
  | .pair a b => application "Pair" [a.trace, b.trace]
  | .seq a b => application "Seq" [a.trace, b.trace]
  | .nand => application "NAND" []
  | .lit b => application "Lit" [[.number b.toNat]]
  | .word => application "Word" []
  | .cons => application "Cons" []
  | .get i => application "Bit" [[.number i]]
  | .resize n => application "Width" [[.number n]]
  | .shl k => application "Shift" [[.number k]]
  | .scan (w := w) f r => application "Scan" [[.number w], f.trace, r.trace]

def Op.trace (op : Op Γ t) : Trace :=
  match op with
  | .const x => application "Const" [t.trace, [.number x.data.toNat]]
  | .circuit a net => application "Circuit" [t.trace, a.trace Γ.length, net.trace]
  | .uniformBits w => application "UniformBits" [[.number w.n]]

def outputs {Δ : List Ty} : Bundle (View Γ) Δ → List Trace
  | .nil => []
  | .cons x xs => x.trace Γ.length :: outputs xs

def Circuit.trace {Γ Δ : List Ty} : Circuit Γ Δ → Trace
  | .ret ys => application "Return" (outputs ys)
  | .bind op g => [.text "v_{", .number Γ.length, .text "} := "] ++ op.trace ++
      [.text ",\\quad "] ++ g.trace
  | .seq a b => application "Seq" [a.trace, b.trace]
  | .parallel a b => application "Parallel" [a.trace, b.trace]
  | .loop n a => application "Loop" [[.number n], a.trace]

/-- Named calls are shown in place, with their definitions printed separately. -/
def Plan.trace {Γ Δ : List Ty} {g : Circuit Γ Δ} : Plan g → Trace
  | .basic a => a.trace
  | .call (Γ := ins) (Δ := outs) _ p =>
    [.name p.name, .text "_{"] ++ ports ins ++ [.text "\\to "] ++ ports outs ++ [.text "}"]
  | .seq a b => application "Seq" [a.trace, b.trace]
  | .parallel a b => application "Parallel" [a.trace, b.trace]
  | .loop n a => application "Loop" [[.number n], a.trace]

structure Row where
  name : String
  algorithm : Bool
  layout : Paper.Layout
  signature : Trace
  body : Trace
  work : Nat
  span : Nat
  coins : Nat

def row {g : Circuit Γ Δ} (main : Bool) (p : Page g) (b : Plan g) : Row :=
  ⟨p.name, main, layout p.args g.coins p.body, ports Γ ++ [.text "\\to "] ++ ports Δ,
    b.trace, g.work, g.span, g.coins⟩

def Plan.definitions {Γ Δ : List Ty} {g : Circuit Γ Δ} : Plan g → List Row
  | .basic _ => []
  | .call body p => row false p body :: body.definitions
  | .seq a b | .parallel a b => a.definitions ++ b.definitions
  | .loop _ a => a.definitions

def Submission.rows (p : Problem) (u : Submission p) : List Row :=
  (List.finRange p.count).flatMap fun i ↦
    let a := u.algorithm p.preview i
    row true a.page a.body :: a.body.definitions

end SigabaNeo.Fixed
