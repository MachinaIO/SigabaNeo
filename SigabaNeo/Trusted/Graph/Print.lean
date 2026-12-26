import SigabaNeo.Trusted.Graph.Check

/-!
# Printed forms

Documents and web pages are generated deterministically from the graph. The
printer builds one `Math` tree for every formula and renders it twice: as LaTeX for the document
(`Math.latex`) and as MathML for the web page (`Math.mathml`), so the two cannot differ in content.
Pseudocode is a list of `Line`s that follows the structure of the graph: one line per call, copy,
select, gather or oracle node, and a block per loop.

An IR is printed by name; its meaning is Lean code, which the report shows next to the graph.
-/

namespace SigabaNeo.Graph

/-- A formula. Tokens are written in LaTeX; MathML maps them to Unicode. -/
inductive Math where
  /-- An identifier, such as `x`, `\ell` or `\kappa`. -/
  | ident (tok : String)
  | num (n : String)
  /-- An operator, such as `+`, `\cdot` or `\gets`. -/
  | op (tok : String)
  /-- The name of a function or IR. -/
  | fn (name : String)
  | text (s : String)
  | row (ms : List Math)
  | sub (base idx : Math)
  | sup (base exp : Math)
  /-- `(m)` with the given delimiters. -/
  | fence (l r : String) (m : Math)
  deriving Repr, Inhabited, BEq

namespace Math

/-- The Unicode form of a LaTeX token. -/
def unicode (tok : String) : String :=
  match tok with
  | "\\kappa" => "κ" | "\\ell" => "ℓ" | "\\alpha" => "α" | "\\beta" => "β" | "\\gamma" => "γ"
  | "\\delta" => "δ" | "\\epsilon" => "ε" | "\\eta" => "η" | "\\theta" => "θ" | "\\lambda" => "λ"
  | "\\mu" => "μ" | "\\nu" => "ν" | "\\pi" => "π" | "\\rho" => "ρ" | "\\sigma" => "σ"
  | "\\tau" => "τ" | "\\phi" => "φ" | "\\chi" => "χ" | "\\psi" => "ψ" | "\\omega" => "ω"
  | "\\Theta" => "Θ" | "\\cdot" => "·" | "\\gets" => "←" | "\\le" => "≤" | "\\ge" => "≥"
  | "\\ne" => "≠" | "\\lceil" => "⌈" | "\\rceil" => "⌉" | "\\lfloor" => "⌊" | "\\rfloor" => "⌋"
  | "\\sum" => "∑" | "\\bmod" => "mod" | "\\in" => "∈" | "\\times" => "×" | "\\N" => "ℕ"
  | "\\Z" => "ℤ" | "\\log" => "log" | "\\ldots" => "…" | "\\mid" => "∣" | "\\forall" => "∀"
  | "\\langle" => "⟨" | "\\rangle" => "⟩" | "\\{" => "{" | "\\}" => "}" | "\\to" => "→"
  | t => t

def escape (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;" | '"' => "&quot;" | c => c.toString) ""

/-- A function name: letters, digits and `_` only, so it cannot inject LaTeX. -/
def safeName (s : String) : String :=
  if !s.isEmpty && s.all fun c => c.isAlphanum || c == '_' then s else "?"

/-- An identifier token: a letter, digits, or one LaTeX command. -/
def safeTok (s : String) : String :=
  match s.toList with
  | '\\' :: cs => if !cs.isEmpty && cs.all Char.isAlpha then s else "?"
  | cs => if !cs.isEmpty && cs.all fun c => c.isAlphanum || c == '\'' then s else "?"

partial def latex : Math → String
  | ident t => if (safeTok t).length > 1 && !(safeTok t).startsWith "\\" then
      "\\mathit{" ++ safeTok t ++ "}" else safeTok t
  | num n => n
  | op t => if t.startsWith "\\" then " " ++ t ++ " " else t
  | fn n => "\\mathsf{" ++ (safeName n).replace "_" "\\_" ++ "}"
  | text s => "\\text{" ++ String.ofList (s.toList.filter fun c => c.isAlphanum || c == ' ') ++ "}"
  | row ms => String.join (ms.map latex)
  | sub b i => "{" ++ latex b ++ "}_{" ++ latex i ++ "}"
  | sup b e => "{" ++ latex b ++ "}^{" ++ latex e ++ "}"
  | fence l r m => "\\left" ++ l ++ latex m ++ "\\right" ++ r

partial def mathml : Math → String
  | ident t => "<mi>" ++ escape (unicode (safeTok t)) ++ "</mi>"
  | num n => "<mn>" ++ escape n ++ "</mn>"
  | op t => "<mo>" ++ escape (unicode t) ++ "</mo>"
  | fn n => "<mi mathvariant=\"sans-serif\">" ++ escape (safeName n) ++ "</mi>"
  | text s => "<mtext>" ++ escape s ++ "</mtext>"
  | row ms => "<mrow>" ++ String.join (ms.map mathml) ++ "</mrow>"
  | sub b i => "<msub>" ++ mathml b ++ "<mrow>" ++ mathml i ++ "</mrow></msub>"
  | sup b e => "<msup>" ++ mathml b ++ "<mrow>" ++ mathml e ++ "</mrow></msup>"
  | fence l r m =>
    let d := fun (x : String) => if x = "." then "" else "<mo>" ++ escape (unicode x) ++ "</mo>"
    "<mrow>" ++ d l ++ mathml m ++ d r ++ "</mrow>"

/-- A complete `<math>` element. -/
def mathmlBlock (m : Math) : String := "<math>" ++ mathml m ++ "</math>"

def paren (m : Math) : Math := fence "(" ")" m

def commas (ms : List Math) : Math := row (ms.intersperse (op ","))

end Math

open Math

/-! ### Sizes and orders -/

/-- Binding strength of a size expression. -/
def Size.level : Size → ℕ
  | .add .. => 1
  | .mul .. => 2
  | _ => 3

def Size.startsWithDigit : Size → Bool
  | .const _ => true
  | .mul a _ => a.startsWithDigit
  | _ => false

def Size.math : Size → Math
  | .const n => num (toString n)
  | .kappa => ident "\\kappa"
  | .var x => ident x
  | .add a b => row [a.math, op "+", if b.level < 1 then paren b.math else b.math]
  | .mul a b =>
    row [if a.level < 2 then paren a.math else a.math,
      if b.startsWithDigit then op "\\cdot" else row [],
      if b.level < 3 then paren b.math else b.math]
  | .clog2 a => fence "\\lceil" "\\rceil" (row [Math.sub (op "\\log") (num "2"), a.math])
  | .pow2 a => sup (num "2") a.math

def Rate.math (r : Rate) : Math :=
  let k : Math := match r.d with
    | 0 => row []
    | 1 => ident "\\kappa"
    | d => sup (ident "\\kappa") (num (toString d))
  let l : Math := match r.e with
    | 0 => row []
    | 1 => row [op "\\log", ident "\\kappa"]
    | e => row [sup (op "\\log") (num (toString e)), ident "\\kappa"]
  row [ident "\\Theta", paren (if r.d = 0 && r.e = 0 then num "1" else row [k, l])]

def Rate.optMath : Option Rate → Math
  | some r => r.math
  | none => text "no certified order"

/-! ### Lines -/

/-- One printed line of pseudocode. `kind` is one of `call`, `parallel`, `loop`, `until`, `end`,
`copy`, `select`, `gather`, `oracle`, `invoke`. `links` names the IRs and subgraphs the line
uses. -/
structure Line where
  depth : ℕ
  kind : String
  math : Math
  links : List String := []
  deriving Repr, Inhabited

/-! ### Graphs -/

def Index.math (x : Index) : Math :=
  let terms := x.terms.map fun (v, c) => if c == .const 1 then ident v else
    row [if c.level < 2 then paren c.math else c.math, ident v]
  let parts := terms ++ (if x.base == .const 0 && !terms.isEmpty then [] else [x.base.math])
  row (parts.intersperse (op "+"))

/-- `x_{i}`, or `x_{[i, i + c)}` for `c` elements. -/
def Ref.math (r : Ref) (count : Size := 1) : Math :=
  if count == .const 1 then Math.sub (ident r.buf) r.idx.math
  else Math.sub (ident r.buf) (fence "[" ")" (row [r.idx.math, op ",", r.idx.math, op "+", count.math]))

def tupleOf (ms : List Math) : Math := match ms with
  | [m] => m
  | ms => paren (commas ms)

def portCounts (d : IR) (ps : List Size) (outputs : Bool) : List Size :=
  (if outputs then d.outputs else d.inputs).map fun p => p.count.subst (substOf (d.params.zip ps))

mutual
/-- The pseudocode lines of a node. A call of an IR named in `multi`, which has several
implementations in the implementation, shows the label of the one it uses. -/
def Node.lines (multi : List String) (d : ℕ) : Node → List Line
  | .call c ps ins outs =>
    let ir := c.ir.name
    let ic := portCounts c.ir ps false
    let oc := portCounts c.ir ps true
    let refs := fun (rs : List Ref) (cs : List Size) =>
      rs.zipIdx.map fun (r, k) => r.math (cs.getD k 1)
    let name := if multi.contains ir then sup (fn ir) (text c.impl.label) else fn ir
    let head := if ps.isEmpty then name else Math.sub name (commas (ps.map Size.math))
    [⟨d, "call", row [tupleOf (refs outs oc), op "\\gets", head, paren (commas (refs ins ic))],
      [ir]⟩]
  | .seq ns => Node.linesAll multi d ns
  | .parallel i n b => ⟨d, "parallel", row [ident i, op "<", n.math], []⟩ ::
      (b.lines multi (d + 1) ++ [⟨d, "end", row [], []⟩])
  | .loop i n b => ⟨d, "loop", row [ident i, op "<", n.math], []⟩ ::
      (b.lines multi (d + 1) ++ [⟨d, "end", row [], []⟩])
  | .until i m s b => ⟨d, "until", row [ident i, op "<", m.math, op ",", text " until ",
      s.math, op "\\ne", num "0"], []⟩ :: (b.lines multi (d + 1) ++ [⟨d, "end", row [], []⟩])
  | .copy dst src c => [⟨d, "copy", row [dst.math c, op "\\gets", src.math c], []⟩]
  | .select dst c a b => [⟨d, "select", row [dst.math, op "\\gets",
      fence "\\{" "." (row [a.math, text " if ", c.math, op "\\ne", num "0", op ",", b.math,
        text " otherwise"])], []⟩]
  | .gather dst buf x => [⟨d, "gather", row [dst.math, op "\\gets", Math.sub (ident buf) x.math], []⟩]
  | .oracle o ins outs => [⟨d, "oracle", row [tupleOf (outs.map fun (r, c) => r.math c),
      op "\\gets", sup (fn o) (text "oracle"), paren (commas (ins.map fun (r, c) => r.math c))], []⟩]
  | .invoke s sz bufs => [⟨d, "invoke", row [
      if sz.isEmpty then fn s else Math.sub (fn s) (commas (sz.map Size.math)),
      paren (commas (bufs.map ident))], [s]⟩]

def Node.linesAll (multi : List String) (d : ℕ) : List Node → List Line
  | [] => []
  | n :: ns => Node.lines multi d n ++ Node.linesAll multi d ns
end

/-! ### LaTeX pseudocode -/

/-- `algorithmicx` lines. -/
def Line.latexLines (ls : List Line) : String :=
  String.join <| ls.map fun l =>
    let ind := String.mk (List.replicate (2 * l.depth + 2) ' ')
    let m := "$" ++ l.math.latex ++ "$"
    ind ++ match l.kind with
      | "parallel" => "\\ForAll{" ++ m ++ "} \\Comment{parallel}\n"
      | "loop" => "\\For{" ++ m ++ "}\n"
      | "until" => "\\For{" ++ m ++ "}\n"
      | "end" => "\\EndFor\n"
      | _ => "\\State " ++ m ++ "\n"

end SigabaNeo.Graph
