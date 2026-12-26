import SigabaNeoStd.Lattices.PKE.Regev
import SigabaNeoLatex

/-! Check the syntax, scope, schedule, coverage and execution law of the printed mathematics. -/

namespace SigabaNeo.Tests.Paper

open SigabaNeo.Paper SigabaNeo.Lattices.PKE
open SigabaNeo.Lattices.PKE.Regev.Paper

example : Regev.data.paper = book := rfl

example : (parameters.formulas.map Formula.latex).mapM Formula.parse = some parameters.formulas ∧
    parameters.Sound := parameters.certified

#guard parameters.formulas.length == 5
#guard Header.fixedSizes parameters == []
#guard (parameters.formulas[2]!).latex == "\\SNeq { q } { \\SNpower { 2 } { K } }"
#guard (Term.numeral 1024).latex == "\\SNdigits { \\SNdigits { \\SNdigits { 1 } { 0 } } { 2 } } { 4 }"
#guard (Header.valid (g := Regev.regev)
    (.bind .kappa (.derived id) (.var .kappa) (fun _ ↦ rfl) .done)) == false

example (n : ℕ) :
    (encPage.layout.formulas.map Formula.latex).mapM Formula.parse =
      some (encPage.atIndex n).formulas ∧ encPage.law.Sound :=
  encPage.certified n

example (a b : Formula) (h : a.latex = b.latex) : a = b :=
  Formula.latex_injective h

private def scope : Scope := [(.x, ℕ), (.y, ℕ), (.z, ℕ)]
private def expr : Term scope ℕ := .sub (.var .x) (.add (.var .y) (.var .z))

example : expr.eval (10, 4, 2, ()) = 4 := rfl

#guard expr.formula.latex ==
  "\\SNsub { \\mathbf{x} } { \\SNparen { \\SNadd { \\mathbf{y} } { \\mathbf{z} } } }"
#guard Formula.parse expr.formula.latex == some expr.formula
#guard Formula.parse (" " ++ expr.formula.latex) == none
#guard Formula.parse (expr.formula.latex ++ " }") == none
#guard Formula.parse "\\SNsub { \\mathbf{x} } {" == none
#guard Formula.parse "\\input{untrusted}" == none
#guard Formula.parse "\\mathbf{x} \\mathbf{y}" == none
#guard (Layout.mk [.x] [(.x, .atom .x)] [.x] [] [.atom .security]).valid == false
#guard (Layout.mk [.x] [(.z, .atom .x)] [.z] [(.z, .atom .y)] [.atom .security]).valid == false
#guard (Layout.mk [.x] [(.z, .atom .x)] [.z] [(.x, .atom .e), (.x, .atom .b)] [.atom .security]).valid == false
#guard (Layout.mk [.zero] [(.z, .atom .zero)] [.z] [] [.atom .security]).valid == false
#guard encPage.layout.arguments ==
  [.binary .equal (.atom .pk) (.binary .pair (.atom .rho) (.atom .b)), .atom .mu]
example : keyPage.layout.arguments = [.atom .security] := rfl
example : keyPage.layout.samples.head? = some (.binary .uniformDraw (.atom .rho) (.atom .seedSpace)) := rfl
#guard encPage.layout.samples.length == 2
#guard encPage.layout.outputs == [.ct]

-- Check the expected type before testing rejection. An unrelated type error must fail the control.
example : True := by
  let _ : Header Regev.regev := .bind .eta (.size "eta" (by decide +kernel))
    (.add (.var .kappa) .one) (by intro κ; exact Regev.env_eta κ) .done
  fail_if_success
    let _ : Header Regev.regev := .bind .eta (.size "eta" (by decide +kernel))
      (.add (.var .kappa) (.nat 2)) (by intro κ; exact Regev.env_eta κ) .done
  let _ : Term scope ℕ := .var .x
  fail_if_success let _ : Term scope ℕ := .var .b
  fail_if_success let _ : Term scope Bool := .var .x
  let _ : Book Regev.regev 2 := .equations parameters (by decide +kernel) [keyPage, encPage, decPage] rfl
  fail_if_success let _ : Book Regev.regev 2 := .equations parameters (by decide +kernel) [keyPage, decPage] rfl
  fail_if_success let _ : Book Regev.regev 2 := .equations parameters (by decide +kernel) [encPage, keyPage, decPage] rfl
  let _ : Law Regev.regev "Enc" .all encModel 2 := encPage.law
  fail_if_success let _ : Law Regev.regev "Dec" .all encModel 2 := encPage.law
  fail_if_success let _ : Law Regev.regev "Enc" .positive encModel 2 := encPage.law
  trivial

#print axioms SigabaNeo.Paper.Formula.parse_iff
#print axioms SigabaNeo.Paper.Parameters.certified
#print axioms SigabaNeo.Paper.Page.certified
#print axioms SigabaNeo.Lattices.PKE.Regev.Paper.book

end SigabaNeo.Tests.Paper
