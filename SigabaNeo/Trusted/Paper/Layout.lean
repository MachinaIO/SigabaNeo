import SigabaNeo.Trusted.Paper.Term
import SigabaNeo.Trusted.Paper.Sampling

/-! Typed equations and their presentation, independent of the implementation model. -/
namespace SigabaNeo.Paper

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
    | .binary .app (.atom .matrixHash) _ => .binary .assign (.atom key) rhs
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

end SigabaNeo.Paper
