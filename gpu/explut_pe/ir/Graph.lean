import PE.ExpLUT.Practical.IR.Text

/-! Portable graph loader. Reads the same text on both Lean releases. -/
open ExpLUTIR

private def ensure (h : Bool) (msg : String) : IO Unit := do
  unless h do throw (IO.userError msg)

private def sample : String := emitText exportProgram

private def checkFile (file : String) : IO Bundle := do
  let text ← IO.FS.readFile file
  let some g := parseText text | throw (IO.userError "malformed graph or token")
  for s in [Stage.setup,.keyGen,.enc,.dec] do
    let some body := validate s (g.stage s)
      | throw (IO.userError s!"ill-typed body or invalid draw sites in {repr s}")
    IO.println s!"{repr s} nodes={body.ops.length} draws={sites s |>.length} {String.intercalate " " (body.ops.map Op.spelling)}"
  ensure (canonical g) "well-typed program outside the compiled templates"
  return g

private def check (file : String) : IO Unit := do
  let src ← IO.FS.readFile file
  ensure (src == sample) "fixture differs from the checked graph"
  let g ← checkFile file
  ensure (emitText g == src && (readText src).isSome) "loading failed"
  ensure (supported ("\n " ++ src.replace " " "  ")) "whitespace broke the graph"
  let broken := [
    ("version", "ExpLUT 1", "ExpLUT 2"),
    ("unknown operation", "trap unit", "oracle unit"),
    ("missing stage", "KeyGen\n", ""),
    ("empty stack", "evalPK ref", "evalPK snd ref"),
    ("extra operand", "errTop unit", "errTop unit unit"),
    ("incomplete handle", "decode ref 0", "decode ref"),
    ("bad index", "decode ref 0", "decode ref -1"),
    ("missing return", "return ref 0\nDec", "Dec")]
  for (label,old,new) in broken do
    ensure ((parseText (src.replace old new)).isNone) s!"accepted malformed syntax in {label}"
  ensure ((parseText (src ++ "return unit\n")).isNone) "accepted trailing data"
  let bad := [
    ("unbound", "decode ref 0", "decode ref 999999"),
    ("projection", "lift ref 0", "lift ref 0 fst"),
    ("basis or shape", "lift ref 0 ref 1 pair", "lift ref 1 ref 0 pair"),
    ("secret type", "encrypt ref 7 ref 6", "encrypt ref 7 ref 5"),
    ("stage output", "return ref 0 ref 8 pair", "return ref 0"),
    ("duplicated trap", "trap unit", "trap unit\ntrap unit"),
    ("wrong stage", "trap unit", "ternary unit\ntrap unit"),
    ("invalid sharing", "companion ref 8 fst ref 7", "companion ref 8 fst ref 0")]
  for (label,old,new) in bad do
    let some v := parseText (src.replace old new) | throw (IO.userError s!"syntax of {label}")
    ensure ((!v.valid) && (load v).isNone && !canonical v) s!"accepted bad graph in {label}"
  let sameCount : Listing := .bind .extension .unit (.bind .extension .unit (.ret (.read 0)))
  ensure ((sameCount.check [Stage.keyGen.input] Stage.keyGen.output).isSome &&
    (validate .keyGen sameCount).isNone) "substituted a second extension site for the column site"
  let changed := src.replace "decode ref 0" "decode ref 0\ndecode ref 1"
  let some other := parseText changed | throw (IO.userError "rewritten graph")
  ensure (other.valid && (readText changed).isSome && !supported changed)
    "well-typed unsupported rewrite was misclassified"
  IO.println s!"Validated four stages, {broken.length+1} syntax errors, {bad.length+1} type/effect errors and an unsupported rewrite"

def main (args : List String) : IO Unit := do
  match args with
  | ["emit"] => IO.print sample
  | ["check", f] => discard (checkFile f)
  | ["test", f] => check f
  | _ => throw (IO.userError "usage: Graph.lean emit | check FILE | test FILE")
