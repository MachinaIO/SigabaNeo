import SigabaNeo.Trusted.Circuit

/-!
# Readable syntax for implementation circuits (docs/CIRCUIT.md)

The term `circuit "title"` followed by indented items elaborates to an `Implementation`; nothing
here is trusted. Components and their implementations are ordinary Lean values (`Component`, `Impl component`).

```
def schoolbook : Implementation := circuit "PolyMul (schoolbook)"
  sizes
    L := ⌈log₂ κ⌉
    N := 2 ^ (L + 1)
    w := 2 * L + 8
  buffers
    a b c : N × w
    q : w
    acc : 2 * N × w
  algorithm Mul (a b q) → (c)
    loop i < N
      parallel j < N
        acc[i + j] ← MulAddMod.columns⟨w⟩(acc[i + j], a[i], b[j], q)
    parallel k < N
      c[k] ← SubMod.columns⟨w⟩(acc[k], acc[N + k], q)
```

A buffer `x : n × w` has `n` elements of `w` bits; `x : w` has one. In a circuit, `x[e]` is the
element at `e`, `x[e +: n]` the `n` elements from `e`, and `x` the element at `0`. Indices are
size expressions; the elaborator splits them into a base and coefficients of the loop variables,
so `p * (L + 1) + s` is affine in `p` and `s`. A call names a Lean constant of type `Impl component`:
the implementation it chooses, and with it the Component.

| node | syntax |
| --- | --- |
| call | `outs ← X⟨sizes⟩(ins)` |
| sequential loop | `loop i < n` and an indented block |
| parallel loop | `parallel i < n` and an indented block |
| bounded loop | `until i < m stop x[e]` and an indented block |
| copy | `x[e] ← y[f]`, or `x[e +: n] ← y[f +: n]` |
| select | `x ← if c then y else z` |
| gather | `x ← gather buf at y` |
| oracle | `outs ← oracle O(ins)` (`O` an identifier or a channel numeral), ports with `+: n` |
| subcircuit | `S⟨sizes⟩(buffers)` |

Size expressions use numbers, names, `κ`, `+`, `*`, `2 ^ e`, `⌈log₂ e⌉` and `nthRoot(q, e)`.
-/

namespace SigabaNeo.DSL.CircuitSyntax

open Lean

/-! ### Syntax -/

declare_syntax_cat sgg_size
syntax:max (name := szNum) num : sgg_size
syntax:max (name := szVar) ident : sgg_size
syntax:max (name := szParen) "(" sgg_size ")" : sgg_size
syntax:max (name := szRoot) "nthRoot(" num "," sgg_size ")" : sgg_size
syntax:max (name := szLog) "⌈" &"log₂" sgg_size "⌉" : sgg_size
syntax:75 (name := szPow) num " ^ " sgg_size:75 : sgg_size
syntax:70 (name := szMul) sgg_size:70 " * " sgg_size:71 : sgg_size
syntax:65 (name := szAdd) sgg_size:65 " + " sgg_size:66 : sgg_size

declare_syntax_cat sgg_ref
syntax:max (name := refWhole) ident : sgg_ref
syntax:max (name := refAt) ident "[" sgg_size "]" : sgg_ref
syntax:max (name := refRange) ident "[" sgg_size " +: " sgg_size "]" : sgg_ref

declare_syntax_cat sgg_node (behavior := both)
syntax (name := nCall) sgg_ref,+ " ← " ident ("⟨" sgg_size,* "⟩")? "(" sgg_ref,* ")" : sgg_node
syntax (name := nCopy) sgg_ref " ← " sgg_ref : sgg_node
syntax (name := nSelect) sgg_ref " ← " "if " sgg_ref " then " sgg_ref " else " sgg_ref : sgg_node
syntax (name := nGather) sgg_ref " ← " &"gather " ident &" at " sgg_ref : sgg_node
syntax (name := nOracle) sgg_ref,+ " ← " &"oracle " (ident <|> num) "(" sgg_ref,* ")" : sgg_node
syntax (name := nLoop) &"loop " ident " < " sgg_size many1Indent(sgg_node) : sgg_node
syntax (name := nParallel) &"parallel " ident " < " sgg_size many1Indent(sgg_node) : sgg_node
syntax (name := nUntil) &"until " ident " < " sgg_size &" stop " sgg_ref many1Indent(sgg_node) :
  sgg_node
syntax (name := nInvoke) ident ("⟨" sgg_size,* "⟩")? "(" ident,* ")" : sgg_node

declare_syntax_cat sgg_sizedef
syntax (name := sizeDef) ident " := " sgg_size : sgg_sizedef

declare_syntax_cat sgg_buffer
syntax (name := bufDef) ident+ " : " sgg_size (" × " sgg_size)? : sgg_buffer

declare_syntax_cat sgg_item (behavior := both)
syntax (name := iVocabulary) &"vocabulary " num : sgg_item
syntax (name := iSizes) &"sizes" many1Indent(sgg_sizedef) : sgg_item
syntax (name := iBuffers) &"buffers" many1Indent(sgg_buffer) : sgg_item
syntax (name := iSubcircuit) &"subcircuit " ident ("⟨" ident* "⟩")? "(" ident* ")"
  many1Indent(sgg_node) : sgg_item
syntax (name := iAlgorithm) &"algorithm " ident "(" ident* ")" " → " "(" ident* ")"
  many1Indent(sgg_node) : sgg_item
syntax (name := iAssumptions) &"assumptions " ident,+ : sgg_item

/-- An implementation circuit. -/
syntax (name := circuitTerm) "circuit " str many1Indent(sgg_item) : term

/-! ### Elaboration to terms -/

open SigabaNeo (Size)

def nameOf (x : Syntax) : String := x.getId.eraseMacroScopes.toString

/-- An oracle name: an identifier, or a numeral naming an oracle channel. -/
def oracleName (x : Syntax) : String :=
  match x.isNatLit? with
  | some n => toString n
  | none => nameOf x

/-- The elements of a `p,*` or `p+` node. -/
def elems (s : Syntax) : Array Syntax := if s.getNumArgs == 0 then #[] else s.getSepArgs

def strList (xs : Array String) : MacroM Term := do
  let ts : Array Term := xs.map fun x => quote x
  `([$ts,*])

partial def size (s : Syntax) : MacroM Size := do
  let k := s.getKind
  if k == ``szNum then return .const s[0].isNatLit?.get!
  else if k == ``szVar then
    return if s[0].getId.eraseMacroScopes == `κ then .kappa else .var (nameOf s[0])
  else if k == ``szParen then size s[1]
  else if k == ``szLog then return .clog2 (← size s[2])
  else if k == ``szRoot then return .nthRoot s[1].isNatLit?.get! (← size s[3])
  else if k == ``szPow then
    if s[0].isNatLit? == some 2 then return .pow2 (← size s[2])
    else Macro.throwErrorAt s[0] "only powers of 2 are size expressions"
  else if k == ``szMul then return .mul (← size s[0]) (← size s[2])
  else if k == ``szAdd then return .add (← size s[0]) (← size s[2])
  else Macro.throwErrorAt s "unexpected size expression"

partial def sizeTerm : Size → MacroM Term
  | .const n => `(SigabaNeo.Size.const $(quote n))
  | .kappa => `(SigabaNeo.Size.kappa)
  | .var x => `(SigabaNeo.Size.var $(quote x))
  | .add a b => do `(SigabaNeo.Size.add $(← sizeTerm a) $(← sizeTerm b))
  | .mul a b => do `(SigabaNeo.Size.mul $(← sizeTerm a) $(← sizeTerm b))
  | .clog2 a => do `(SigabaNeo.Size.clog2 $(← sizeTerm a))
  | .pow2 a => do `(SigabaNeo.Size.pow2 $(← sizeTerm a))
  | .nthRoot q a => do `(SigabaNeo.Size.nthRoot $(quote q) $(← sizeTerm a))

def sizeOf (s : Syntax) : MacroM Term := do sizeTerm (← size s)

/-! #### Indices: a base and coefficients of the loop variables -/

def plus : Size → Size → Size
  | .const 0, b => b
  | a, .const 0 => a
  | a, b => .add a b

def times : Size → Size → Size
  | .const 0, _ => .const 0
  | _, .const 0 => .const 0
  | .const 1, b => b
  | a, .const 1 => a
  | a, b => .mul a b

def merge (xs ys : List (String × Size)) : List (String × Size) :=
  ys.foldl (fun acc (v, c) => match acc.lookup v with
    | some c' => acc.map fun (u, d) => if u = v then (u, plus c' c) else (u, d)
    | none => acc ++ [(v, c)]) xs

/-- `e` as `base + Σ coef · v` over the loop variables `vars`, if it is affine in them. -/
partial def linear (vars : List String) (e : Size) : Option (Size × List (String × Size)) :=
  let free (e : Size) := !(vars.any e.mentions)
  match e with
  | .var x => if vars.contains x then some (.const 0, [(x, .const 1)]) else some (e, [])
  | .add a b => do
    let (ba, ta) ← linear vars a
    let (bb, tb) ← linear vars b
    some (plus ba bb, merge ta tb)
  | .mul a b =>
    if free a then (linear vars b).map fun (bb, tb) => (times a bb, tb.map fun (v, c) => (v, times a c))
    else if free b then
      (linear vars a).map fun (ba, ta) => (times ba b, ta.map fun (v, c) => (v, times c b))
    else none
  | e => if free e then some (e, []) else none

def indexTerm (vars : List String) (e : Size) : MacroM Term := do
  let (base, terms) := (linear vars e).getD (e, [])
  let ts ← terms.toArray.mapM fun (v, c) => do `(($(quote v), $(← sizeTerm c)))
  `(({ base := $(← sizeTerm base), terms := [$ts,*] } : SigabaNeo.Circuit.Index))

/-- A reference and its number of elements. -/
def ref (vars : List String) (s : Syntax) : MacroM (Term × Term) := do
  let k := s.getKind
  let buf : Term := quote (nameOf s[0])
  let one ← sizeTerm (.const 1)
  if k == ``refWhole then
    return (← `(({ buf := $buf } : SigabaNeo.Circuit.Ref)), one)
  else if k == ``refAt then
    return (← `(({ buf := $buf, idx := $(← indexTerm vars (← size s[2])) } : SigabaNeo.Circuit.Ref)), one)
  else if k == ``refRange then
    return (← `(({ buf := $buf, idx := $(← indexTerm vars (← size s[2])) } : SigabaNeo.Circuit.Ref)),
      ← sizeOf s[4])
  else Macro.throwErrorAt s "unexpected reference"

def refs (vars : List String) (s : Syntax) : MacroM Term := do
  let ts ← (elems s).mapM fun r => do return (← ref vars r).1
  `([$ts,*])

def refsCounted (vars : List String) (s : Syntax) : MacroM Term := do
  let ts ← (elems s).mapM fun r => do let (t, c) ← ref vars r; `(($t, $c))
  `([$ts,*])

def sizesOpt (s : Syntax) : MacroM Term := do
  let ts ← (if s.getNumArgs == 0 then #[] else elems s[1]).mapM sizeOf
  `([$ts,*])

partial def node (vars : List String) (s : Syntax) : MacroM Term := do
  let k := s.getKind
  let block (vs : List String) (b : Syntax) : MacroM Term := do
    match b.getArgs with
    | #[n] => node vs n
    | ns => do let ts ← ns.mapM (node vs); `(SigabaNeo.Circuit.Node.seq [$ts,*])
  if k == ``nCall then
    let m : Term := ⟨s[2]⟩
    `(SigabaNeo.Circuit.Node.call ⟨_, $m⟩ $(← sizesOpt s[3]) $(← refs vars s[5]) $(← refs vars s[0]))
  else if k == ``nCopy then
    let (d, c) ← ref vars s[0]
    let (src, _) ← ref vars s[2]
    `(SigabaNeo.Circuit.Node.copy $d $src $c)
  else if k == ``nSelect then
    `(SigabaNeo.Circuit.Node.select $((← ref vars s[0]).1) $((← ref vars s[3]).1)
      $((← ref vars s[5]).1) $((← ref vars s[7]).1))
  else if k == ``nGather then
    `(SigabaNeo.Circuit.Node.gather $((← ref vars s[0]).1) $(quote (nameOf s[3]))
      $((← ref vars s[5]).1))
  else if k == ``nOracle then
    `(SigabaNeo.Circuit.Node.oracle $(quote (oracleName s[3])) $(← refsCounted vars s[5])
      $(← refsCounted vars s[0]))
  else if k == ``nLoop || k == ``nParallel then
    let i := nameOf s[1]
    let body ← block (i :: vars) s[4]
    if k == ``nLoop then `(SigabaNeo.Circuit.Node.loop $(quote i) $(← sizeOf s[3]) $body)
    else `(SigabaNeo.Circuit.Node.parallel $(quote i) $(← sizeOf s[3]) $body)
  else if k == ``nUntil then
    let i := nameOf s[1]
    `(SigabaNeo.Circuit.Node.until $(quote i) $(← sizeOf s[3]) $((← ref (i :: vars) s[5]).1)
      $(← block (i :: vars) s[6]))
  else if k == ``nInvoke then
    `(SigabaNeo.Circuit.Node.invoke $(quote (nameOf s[0])) $(← sizesOpt s[1])
      $(← strList ((elems s[3]).map nameOf)))
  else Macro.throwErrorAt s "unexpected circuit node"

def nodes (s : Syntax) : MacroM Term := do
  match s.getArgs with
  | #[n] => node [] n
  | ns => do let ts ← ns.mapM (node []); `(SigabaNeo.Circuit.Node.seq [$ts,*])

/-! ### The circuit term -/

macro_rules
  | `(circuit $title:str $items:sgg_item*) => do
    let mut vocab : Term := quote 1
    let mut sizes : Array Term := #[]
    let mut bufs : Array Term := #[]
    let mut subs : Array Term := #[]
    let mut algs : Array Term := #[]
    let mut assumptions : Array String := #[]
    for it in items.map (·.raw) do
      let k := it.getKind
      if k == ``iVocabulary then vocab := ⟨it[1]⟩
      else if k == ``iSizes then
        for d in it[1].getArgs do
          sizes := sizes.push (← `(($(quote (nameOf d[0])), $(← sizeOf d[2]))))
      else if k == ``iBuffers then
        for b in it[1].getArgs do
          let (len, width) ← if b[3].getNumArgs == 0 then pure (← sizeTerm (.const 1), ← sizeOf b[2])
            else pure (← sizeOf b[2], ← sizeOf b[3][1])
          for n in b[0].getArgs do
            bufs := bufs.push (← `(({ name := $(quote (nameOf n)), length := $len, width := $width } :
              SigabaNeo.Circuit.Buffer)))
      else if k == ``iSubcircuit then
        let sps := if it[2].getNumArgs == 0 then #[] else it[2][1].getArgs.map nameOf
        let n : Term := quote (nameOf it[1])
        let sp ← strList sps
        let bp ← strList (it[4].getArgs.map nameOf)
        let body ← nodes it[6]
        let g ← `(SigabaNeo.Circuit.Subcircuit.mk $n $sp $bp $body)
        subs := subs.push g
      else if k == ``iAlgorithm then
        let n : Term := quote (nameOf it[1])
        let ins ← strList (it[3].getArgs.map nameOf)
        let outs ← strList (it[7].getArgs.map nameOf)
        let body ← nodes it[9]
        let a ← `(SigabaNeo.Circuit.Algorithm.mk $n $ins $outs $body)
        algs := algs.push a
      else if k == ``iAssumptions then assumptions := assumptions ++ (elems it[1]).map nameOf
    `(({ name := $title, vocabulary := $vocab, sizes := [$sizes,*],
          buffers := [$bufs,*], subcircuits := [$subs,*], algorithms := [$algs,*],
          assumptions := $(← strList assumptions) } : SigabaNeo.Circuit.Implementation))

end SigabaNeo.DSL.CircuitSyntax
