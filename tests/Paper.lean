import SigabaNeoStd.Lattices.PKE.Regev
import SigabaNeoLatex

/-! Check the syntax, scope, schedule, coverage and execution law of the printed mathematics. -/

namespace SigabaNeo.Tests.Paper

open SigabaNeo.Paper SigabaNeo.Lattices.PKE
open SigabaNeo.Lattices.PKE.Regev.Paper

example : Regev.data.paper = book := rfl

example : parameters.Sound := parameters.certified

#guard parameters.formulas.length == 5
#guard Header.fixedSizes parameters == []
#guard (parameters.formulas[2]!).latex == "q = 2^{K}"
#guard (Term.numeral 1024).latex == "1024"
#guard (Header.valid (g := Regev.regev)
    (.bind .kappa (.derived id) (.var .kappa) (fun _ ↦ rfl) .done)) == false

example (n : ℕ) : keyPage.layout = keyPage.atIndex n ∧ keyPage.law.Sound :=
  keyPage.certified n

example (n : ℕ) : encPage.layout = encPage.atIndex n ∧ encPage.law.Sound :=
  encPage.certified n

private def scope : Scope := [(.x, ℕ), (.y, ℕ), (.z, ℕ)]
private def expr : Term scope ℕ := .sub (.var .x) (.add (.var .y) (.var .z))

example : expr.eval (10, 4, 2, ()) = 4 := rfl

#guard expr.formula.latex == "\\mathbf{x} - (\\mathbf{y} + \\mathbf{z})"
#guard (Term.mul (Term.nat (Γ := scope) 2) (Term.nat 3)).formula.latex == "2 \\cdot 3"
#guard (Term.mul (α := ℕ) (Term.var (Γ := scope) .x)
  (Term.add (.var .y) (.var .z))).formula.latex == "\\mathbf{x} (\\mathbf{y} + \\mathbf{z})"
#guard (Formula.binary .index (.atom .Aaut) (.atom .k)).latex ==
  "\\mathbf{A}^{\\mathsf{aut}}_{k}"
#guard (Formula.binary .index (.atom .A0) (.atom .i)).latex ==
  "{\\mathbf{A}_{0}}_{i}"
#guard (Formula.binary .power (.atom .chiE) (.atom .mB)).latex == "\\chi_{e}^{m_B}"
example : keyPage.layout.samples[1]? = encPage.layout.samples[0]? := rfl
#guard (encPage.layout.samples[0]!).latex == "\\mathbf{A} \\coloneqq H(\\rho)"
#guard (encPage.layout.equations[0]!).latex ==
  "\\mathbf{u} \\coloneqq \\mathbf{A}^\\top \\mathbf{r}"
#guard (encPage.layout.equations[1]!).latex ==
  "v \\coloneqq \\langle \\mathbf{b}, \\mathbf{r} \\rangle + \\frac{q}{2} \\mu"
#guard (encPage.layout.samples[1]!).latex == "\\mathbf{r} \\xleftarrow{\\$} \\{0,1\\}^{m}"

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

#print axioms SigabaNeo.Paper.Parameters.certified
#print axioms SigabaNeo.Paper.Page.certified
#print axioms SigabaNeo.Lattices.PKE.Regev.Paper.matrixSource_law
#print axioms SigabaNeo.Lattices.PKE.Regev.Paper.book

end SigabaNeo.Tests.Paper
