import SigabaNeoLatex.Render

/-!
# Paragraphs for mathematical constructions

The vocabulary fixes the labels, grouping and short reading cues. The only operations on
the equation sequence are splitting it into consecutive runs and identifying final outputs.
A page cannot supply prose, TeX, HTML or a replacement equation.
-/

namespace SigabaNeoLatex

open SigabaNeo.Paper
open Lean (Json toJson)

private def heading : String → String
  | "keyGen" | "KeyGen" => "Key generation"
  | "enc" | "Enc" => "Encryption"
  | "dec" | "Dec" => "Decryption"
  | "setup" | "Setup" => "Setup"
  | "Sim" => "Simulation"
  | _ => "Algorithm"

/-- A name in a margin or a paragraph is a reading aid. The circuit name remains exact. -/
private def drawCue : Draws → String
  | [(.rho, .unary .uniform (.atom .seedSpace)),
      (.A, .binary .app (.atom .matrixHash) (.atom .rho)),
      (.s, .unary .uniform (.atom .secretSpace)), (.e, _)] =>
    "Draw a seed, derive the matrix and sample both vectors."
  | [(.A, .binary .app (.atom .matrixHash) (.atom .rho)),
      (.r, .unary .uniform (.atom .maskSpace))] =>
    "Recompute the matrix and draw a mask."
  | [(.abar, _), (.T, _), (.B2, _), (.H, _), (.a, _), (.A0, _), (.Ain, _), (.Aaut, _), (.d, _)] =>
    "Sample the trapdoor and the public data as follows."
  | [(.sbar, _), (.eb, _), (.e, _), (.eaut, _), (.ebot, _), (.ein, _), (.e0, _), (.em, _)] =>
    "Draw the secret and the errors."
  | [(.p, .unary .uniform (.atom .bigBox))] => "Sample a proposal"
  | [(.b, _), (.h, _), (.cm, _), (.cBot, _), (.c0, _), (.cin, _), (.caut, _)] =>
    "Sample the ciphertext components independently."
  | [_] => "Sample"
  | _ => "Sample the following values."

/-- Fixed breaks keep a matrix definition next to the equations that introduce its rows.
A cue never copies an equation or substitutes a different right-hand side. -/
private def nextGroup : List Symbol → Nat × String
  | .firstRow :: .B :: _ => (2, "Form the two rows of the anchor matrix.")
  | .s :: .vHelp :: .vAut :: _ => (3, "Set")
  | .b :: .h :: _ => (2, "Compute the anchor and the helpers.")
  | .cBot :: .Caut :: .Cin :: _ => (3, "Form the bottom rows and the gadget ciphertexts.")
  | .caut :: .cin :: _ => (2, "Encode each digit.")
  | .c0 :: .cm :: _ => (2, "Compute the initial row and the message component.")
  | .yF :: .kappaF :: _ => (2, "Evaluate the ciphertext row and its public offset.")
  | .u :: .res :: _ => (2, "Compute the ciphertext components.")
  | [.b] => (1, "Form the public vector.")
  | .z :: .x :: _ => (2, "Compute the correction.")
  | .kF :: _ => (1, "Apply the acceptance test.")
  | _ => (1, "Compute")

/-- The final block can say “Output” only when its names are exactly the ordered
outputs of the calculation. Otherwise the returned components are listed separately. -/
def paragraphPlan (name : String) (l : Layout) : Json := Id.run do
  let keys := l.rows.map Prod.fst
  let cut := keys.length - l.outputs.length
  let tailOutputs := keys.drop cut == l.outputs
  let mut todo := if tailOutputs then keys.take cut else keys
  let mut groups := #[]
  for _ in [:keys.length] do
    if todo.isEmpty then break
    let (count, cue) := nextGroup todo
    groups := groups.push (Json.mkObj [("count", toJson count), ("cue", cue)])
    todo := todo.drop count
  return Json.mkObj [("heading", heading name), ("sample", drawCue l.draws),
    ("groups", .arr groups), ("outputSuffix", toJson tailOutputs)]

private def usesSymbol (key : Symbol) : Formula → Bool
  | .atom sym => key == sym
  | .unary _ arg => usesSymbol key arg
  | .binary _ lhs rhs => usesSymbol key lhs || usesSymbol key rhs

/-- The notation legend is part of the reviewed vocabulary. It does not infer the
meaning of arbitrary Lean definitions. Only entries present in the construction appear. -/
private def legend : List (List Symbol × String) :=
  [([.etaLaw], "the centered binomial error law"),
   ([.matrixHash], "read the public oracle reply row by row in K-bit entries"),
   ([.hash], "the public oracle on seeds"),
   ([.row], "convert an oracle reply into a matrix over the residue ring"),
   ([.msb], "the high bit of the canonical residue"),
   ([.ringLaw], "the law of independent K-bit coefficients reduced modulo q"),
   ([.chiT], "uniform binary constants in the ring"),
   ([.chiS, .chiE], "secret and error laws with centered binomial coefficients"),
   ([.chiFl], "the flooding law"),
   ([.w, .mB, .ell], "program width, anchor width and attribute length"),
   ([.hSet], "helper indices"),
   ([.kSet], "automorphism indices"),
   ([.dSet], "digit positions"),
   ([.g, .G], "the vector of powers of two and its two-row gadget matrix"),
   ([.sigmaH, .sigmaK], "the helper and public automorphisms"),
   ([.aut], "form a gadget ciphertext from the helpers"),
   ([.digits], "binary gadget decomposition"),
   ([.F], "the branching program described by the input table"),
   ([.short, .trap], "the public map and the trapdoor correction"),
   ([.target], "the target vector for the key equation"),
   ([.bigBox, .testBox], "the proposal and acceptance boxes"),
   ([.assemble], "combine the short coordinates and gadget digits into a key"),
   ([.makeY, .makeKappa], "the evaluated ciphertext row and its public offset"),
   ([.decode], "recover a bit from the constant coefficient")]

/-- Conventional names for the ring and the finite index sets in the vocabulary. -/
private def notationTerm (key : Symbol) : Formula :=
  let fin := fun bound ↦ Formula.unary .range (.atom bound)
  let eq := fun f ↦ Formula.binary .equal (.atom key) f
  match key with
  | .matrixHash =>
    let seed := Formula.atom .rho
    .binary .assign (.binary .app (.atom .matrixHash) seed)
      (.binary .app (.atom .row) (.binary .app (.atom .hash) seed))
  | .polyRing => eq (.atom .quotient)
  | .hSet => eq (.binary .times (fin .addr) (fin .two))
  | .kSet => eq (fin .addr)
  | .dSet => eq (.binary .times (fin .two) (.binary .times (fin .twoTau) (fin .tau)))
  | _ => .atom key

def notationJson (layouts : List Layout) : Json :=
  let formulas := layouts.flatMap Layout.formulas
  let used := legend.filter fun (keys, _) ↦ keys.all fun key ↦ formulas.any (usesSymbol key)
  let used := if formulas.any (usesSymbol .ringLaw) then
      ([.polyRing], "the negacyclic polynomial ring") :: used else used
  .arr (used.filterMap fun (keys, gloss) ↦ do
    let first :: rest := keys | none
    let entry := rest.foldl (fun lhs key ↦ .binary .comma lhs (notationTerm key)) (notationTerm first)
    some (Json.mkObj [("symbol", formulaJson entry), ("gloss", gloss)])).toArray

end SigabaNeoLatex
