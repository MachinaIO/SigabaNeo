import SigabaNeo.Trusted.Paper
import SigabaNeo.Trusted.Paper.Notation
import Lean

/-!
# Static MathML and the joint formula records

Both backends consume the same formula tree. The TeX spelling is shared with the
independent checker. Paragraphs and line breaks are chosen separately.
-/

namespace SigabaNeoLatex

open SigabaNeo.Paper
open Lean (Json)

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
  | .transpose => sup x (op "⊤")
  | .parens => parens x
  | .fst => row (sub "<mi>π</mi>" "<mn>1</mn>" ++ parens x)
  | .snd => row (sub "<mi>π</mi>" "<mn>2</mn>" ++ parens x)
  | .firstRow => sup x (parens "<mn>1</mn>")
  | .secondRow => sup x (parens "<mn>2</mn>")

private def binaryML (x y : String) (numeric : Bool) : Binary → String
  | .decimal => row (x ++ y)
  | .uniformDraw => row (x ++ "<mover><mo>⟵</mo><mo>$</mo></mover>" ++ y)
  | .assign => row (x ++ op "≔" ++ y)
  | .times => row (x ++ op "×" ++ y)
  | .draw => row (x ++ op "←" ++ y)
  | .comma => row (x ++ op "," ++ y)
  | .add => row (x ++ op "+" ++ y)
  | .sub => row (x ++ op "−" ++ y)
  | .mul => row (x ++ (if numeric then op "⋅" else "<mo>&#x2062;</mo>") ++ y)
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
  | .binary b x y => binaryML (mathml x) (mathml y) y.numericFactor b

def formulaJson (f : Formula) : Json :=
  Json.mkObj [("latex", f.latex), ("mathml", "<math>" ++ mathml f ++ "</math>")]

/-- In a signature use the key name. Give its decomposition in the next sentence. -/
private def argumentJson (f : Formula) : Json :=
  match f with
  | .binary .equal lhs _ => (formulaJson f).setObjVal! "binder" (formulaJson lhs)
  | _ => formulaJson f

def layoutJson (l : Layout) : Json :=
  let names := fun (xs : List Symbol) ↦ Json.arr (xs.map (formulaJson ∘ Formula.atom)).toArray
  Json.mkObj [("arguments", Json.arr (l.arguments.map argumentJson).toArray),
    ("inputs", names l.inputs), ("outputs", names l.outputs),
    ("draws", Json.arr (l.samples.map formulaJson).toArray),
    ("equations", Json.arr (l.equations.map formulaJson).toArray)]

end SigabaNeoLatex
