import SigabaNeo.Trusted.Paper
import Lean

/-!
# Backends for the paper alphabet

All TeX commands have their definitions here. Their names, arity and arguments come from
the reversible grammar. No author macros or strings are interpolated into either backend.
-/

namespace SigabaNeoLatex

open SigabaNeo.Paper
open Lean (Json)

private def unaryTex : Unary → String
  | .range => "\\left[#1\\right]"
  | .clog => "\\left\\lceil\\log_2\\!\\left(#1\\right)\\right\\rceil"
  | .uniform => "\\mathcal{U}\\!\\left(#1\\right)"
  | .neg => "-#1"
  | .transpose => "{#1}^{\\mathsf T}"
  | .parens => "\\left(#1\\right)"
  | .fst => "\\pi_1\\!\\left(#1\\right)"
  | .snd => "\\pi_2\\!\\left(#1\\right)"
  | .firstRow => "{#1}^{(1)}"
  | .secondRow => "{#1}^{(2)}"

private def binaryTex : Binary → String
  | .decimal => "#1#2"
  | .uniformDraw => "#1\\xleftarrow{\\$}#2"
  | .assign => "#1\\coloneqq #2"
  | .times => "#1\\times #2"
  | .draw => "#1\\mathrel{\\gets}#2"
  | .comma => "#1,#2"
  | .add => "#1+#2"
  | .sub => "#1-#2"
  | .mul => "#1\\,#2"
  | .dot => "\\left\\langle #1,#2\\right\\rangle"
  | .pair => "\\left(#1,#2\\right)"
  | .app => "#1\\!\\left(#2\\right)"
  | .index => "{#1}_{#2}"
  | .power => "{#1}^{#2}"
  | .sum => "\\sum_{#1}#2"
  | .columns => "\\left[\\,#1\\mid #2\\,\\right]"
  | .rows => "\\begin{pmatrix}#1\\\\#2\\end{pmatrix}"
  | .whenTrue => "#1 & \\text{if } #2"
  | .otherwise => "\\begin{cases}#1\\\\#2 & \\text{otherwise}\\end{cases}"
  | .equal => "#1=#2"
  | .member => "#1\\in #2"
  | .family => "\\left(#2\\right)_{#1}"

/-- Preamble definitions for the very commands consumed by Formula.parse. -/
def macros : String :=
  let macroDef := fun cmd arity body ↦
    "\\newcommand{" ++ cmd ++ "}[" ++ arity ++ "]{" ++ body ++ "}\n"
  String.join (Unary.all.map fun op ↦ macroDef op.token "1" (unaryTex op)) ++
    String.join (Binary.all.map fun op ↦ macroDef op.token "2" (binaryTex op))

private def row (s : String) := "<mrow>" ++ s ++ "</mrow>"
private def op (s : String) := "<mo>" ++ s ++ "</mo>"
private def parens (x : String) := row (op "(" ++ x ++ op ")")
private def sub (x y : String) := "<msub>" ++ x ++ y ++ "</msub>"
private def sup (x y : String) := "<msup>" ++ x ++ y ++ "</msup>"

private def unaryML (x : String) : Unary → String
  | .range => row (op "[" ++ x ++ op "]")
  | .clog => row (op "⌈" ++ sub (op "log") "<mn>2</mn>" ++ parens x ++ op "⌉")
  | .uniform => row ("<mi>𝒰</mi>" ++ parens x)
  | .neg => row (op "−" ++ x)
  | .transpose => sup x "<mi mathvariant=\"sans-serif\">T</mi>"
  | .parens => parens x
  | .fst => row (sub "<mi>π</mi>" "<mn>1</mn>" ++ parens x)
  | .snd => row (sub "<mi>π</mi>" "<mn>2</mn>" ++ parens x)
  | .firstRow => sup x (parens "<mn>1</mn>")
  | .secondRow => sup x (parens "<mn>2</mn>")

private def binaryML (x y : String) : Binary → String
  | .decimal => row (x ++ y)
  | .uniformDraw => row (x ++ "<mover><mo>⟵</mo><mo>$</mo></mover>" ++ y)
  | .assign => row (x ++ op "≔" ++ y)
  | .times => row (x ++ op "×" ++ y)
  | .draw => row (x ++ op "←" ++ y)
  | .comma => row (x ++ op "," ++ y)
  | .add => row (x ++ op "+" ++ y)
  | .sub => row (x ++ op "−" ++ y)
  | .mul => row (x ++ "<mo>&#x2062;</mo><mspace width=\"0.16em\"/>" ++ y)
  | .dot => row (op "⟨" ++ x ++ op "," ++ y ++ op "⟩")
  | .pair => parens (x ++ op "," ++ y)
  | .app => row (x ++ parens y)
  | .index => sub x y
  | .power => sup x y
  | .sum => row (sub (op "∑") x ++ y)
  | .columns => row (op "[" ++ x ++ op "|" ++ y ++ op "]")
  | .rows => parens ("<mtable><mtr><mtd>" ++ x ++ "</mtd></mtr><mtr><mtd>" ++ y ++
      "</mtd></mtr></mtable>")
  | .whenTrue => row (x ++ "<mtext> if </mtext>" ++ y)
  | .otherwise => row (op "{" ++ "<mtable><mtr><mtd>" ++ x ++ "</mtd></mtr><mtr><mtd>" ++
      y ++ "<mtext> otherwise</mtext></mtd></mtr></mtable>")
  | .equal => row (x ++ op "=" ++ y)
  | .member => row (x ++ op "∈" ++ y)
  | .family => sub (parens y) x

def mathml : Formula → String
  | .atom sym => sym.glyph.2
  | .unary u x => unaryML (mathml x) u
  | .binary b x y => binaryML (mathml x) (mathml y) b

def formulaJson (f : Formula) : Json :=
  Json.mkObj [("latex", f.latex), ("mathml", "<math>" ++ mathml f ++ "</math>")]

def layoutJson (l : Layout) : Json :=
  let names := fun (xs : List Symbol) ↦ Json.arr (xs.map (formulaJson ∘ Formula.atom)).toArray
  Json.mkObj [("arguments", Json.arr (l.arguments.map formulaJson).toArray),
    ("inputs", names l.inputs), ("outputs", names l.outputs),
    ("draws", Json.arr (l.samples.map formulaJson).toArray),
    ("equations", Json.arr (l.equations.map formulaJson).toArray)]

end SigabaNeoLatex
