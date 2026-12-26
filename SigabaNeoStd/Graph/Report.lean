import SigabaNeo.Trusted.Graph
import Lean

/-!
# Reports

Everything a reviewer reads about an implementation is generated here from its Lean data
(`docs/GRAPH.md`): the LaTeX document, and the JSON from which `sigaba graph` builds the web page
and the IR table and its diff. The command `#graph_report I` prints the report of the
implementation `I` as one line of JSON.

**Meanings are Lean code.** An IR's precondition and meaning are Lean functions. The report shows
the Lean source of the declaration of every IR, and of every definition of the submission it
uses, as written; the definitions of Lean, Mathlib and the trusted base are shown by name only.

**Identity of IRs.** An IR is identified by the hash of its value without its name: the
parameters, ports, randomness, precondition and meaning. In the hash, a constant of Lean, its
libraries or the trusted base stands for itself, and every other constant is replaced by the hash
of its own value, so renaming an IR or any definition it uses changes no hash, and changing any
of them does. Binder names do not enter the hash, and a field of
an IR is read through to its value. Implementations (labels and costs) are left out,
so they show up as implementation-only changes in the diff. Two IRs with one name and different
hashes are an error of the report. The hash is FNV-1a (64 bits) of the canonical form.
-/

namespace SigabaNeo.Graph.Report

open Lean (Json)

/-! ### Hashes -/

def fnv1a (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def hex (h : UInt64) : String :=
  let s := (Nat.toDigits 16 h.toNat)|> String.ofList
  String.ofList (List.replicate (16 - s.length) '0') ++ s

/-! ### What the elaborator finds -/

/-- An IR as found in the Lean environment. -/
structure IRInfo where
  name : String
  hash : String
  /-- The Lean constant of the IR, if the call names one. -/
  const : String := ""
  /-- The Lean source of its declaration. -/
  source : String := ""
  /-- The definitions of the submission it uses, by Lean name. -/
  uses : List String := []
  deriving Inhabited, Repr

/-- An implementation as found in the Lean environment. -/
structure ImplInfo where
  ir : String
  label : String
  const : String := ""
  source : String := ""
  deriving Inhabited, Repr

/-- A definition of the submission, with its Lean source. -/
structure DefInfo where
  name : String
  source : String
  deriving Inhabited, Repr

/-- The facts the report needs from the environment. -/
structure EnvInfo where
  irs : List IRInfo := []
  impls : List ImplInfo := []
  defs : List DefInfo := []
  deriving Inhabited

/-! ### JSON -/

def _root_.SigabaNeo.Graph.Size.json : Size → Json
  | .const n => Json.mkObj [("k", "const"), ("n", n)]
  | .kappa => Json.mkObj [("k", "kappa")]
  | .var x => Json.mkObj [("k", "var"), ("x", x)]
  | .add a b => Json.mkObj [("k", "add"), ("a", a.json), ("b", b.json)]
  | .mul a b => Json.mkObj [("k", "mul"), ("a", a.json), ("b", b.json)]
  | .clog2 a => Json.mkObj [("k", "clog2"), ("a", a.json)]
  | .pow2 a => Json.mkObj [("k", "pow2"), ("a", a.json)]

def mathJson (m : Math) : Json :=
  Json.mkObj [("latex", m.latex), ("mathml", m.mathmlBlock)]

def rateJson : Option Rate → Json
  | some r => Json.mkObj [("d", r.d), ("e", r.e), ("math", mathJson r.math)]
  | none => Json.mkObj [("math", mathJson (Rate.optMath none))]

def lineJson (l : Line) : Json :=
  Json.mkObj [("depth", l.depth), ("kind", l.kind), ("math", mathJson l.math),
    ("links", Json.arr (l.links.map Json.str).toArray)]

def sizeJson (e : Size) : Json :=
  Json.mkObj [("math", mathJson e.math), ("expr", e.json), ("order", rateJson e.order)]

/-! ### The report -/

section

variable (impl : Implementation) (info : EnvInfo)

/-- The IRs, each with its implementations, in order of first use. -/
def irGroups : List (Op × List Op) :=
  let names := (impl.ops.map (·.ir.name)).eraseDups
  names.filterMap fun n => match impl.ops.filter (·.ir.name == n) with
    | o :: os => some (o, o :: os)
    | [] => none

/-- The IRs with several implementations, whose calls show the label. -/
def multi : List String := (irGroups impl).filterMap fun (o, os) =>
  if os.length > 1 then some o.ir.name else none

/-- The larger of two certified orders. -/
def maxRate : Option Rate → Option Rate → Option Rate
  | some a, some b => some (Rate.max a b)
  | _, _ => none

/-- The order of an implementation's cost at the sizes actually passed, over its call sites. -/
def irOrderAt (o : Op) : Option Rate :=
  let sites := impl.algorithms.flatMap fun a =>
    ((impl.body a).sites impl).filter (Op.same o ·.1) |>.map (·.2.order)
  match sites with
  | [] => none
  | s :: ss => ss.foldl maxRate s

/-- The places that use an IR: algorithm and line number (from 1). -/
def uses (name : String) : List Json :=
  impl.algorithms.flatMap fun a =>
    (a.body.lines (multi impl) 0).zipIdx.filterMap fun (l, k) =>
      if l.links.contains name then some (Json.mkObj [("algorithm", a.name), ("line", (k + 1 : ℕ))])
      else none

def portJson (p : Port) : Json :=
  Json.mkObj [("name", p.name), ("count", mathJson p.count.math), ("width", mathJson p.width.math)]

def irInfo (name : String) : IRInfo :=
  (info.irs.find? (·.name == name)).getD { name, hash := "" }

def implInfo (o : Op) : ImplInfo :=
  (info.impls.find? fun i => i.ir == o.ir.name && i.label == o.impl.label).getD
    { ir := o.ir.name, label := o.impl.label }

def implJson (o : Op) : Json :=
  let i := implInfo info o
  Json.mkObj [("impl", o.impl.label), ("lean", i.const), ("source", i.source),
    ("cost", mathJson (Math.row [Math.ident "\\Theta", Math.paren o.impl.cost.math])),
    ("costExpr", o.impl.cost.json), ("orderAtUse", rateJson (irOrderAt impl o))]

def irJson (g : Op × List Op) : Json :=
  let d := g.1.ir
  let i := irInfo info d.name
  Json.mkObj [("name", d.name), ("hash", i.hash), ("lean", i.const), ("source", i.source),
    ("uses_definitions", Json.arr (i.uses.map Json.str).toArray),
    ("params", Json.arr (d.params.map Json.str).toArray),
    ("inputs", Json.arr (d.inputs.map portJson).toArray),
    ("outputs", Json.arr (d.outputs.map portJson).toArray),
    ("rand", mathJson d.rand.math),
    ("implementations", Json.arr (g.2.map (implJson impl info)).toArray),
    ("uses", Json.arr (uses impl d.name).toArray)]

def metricsJson (m : Metrics) : Json :=
  Json.mkObj [("work", sizeJson m.work), ("latency", sizeJson m.latency),
    ("irSum", sizeJson m.irSum)]

def algorithmJson (a : Algorithm) : Json :=
  Json.mkObj [("name", a.name), ("inputs", Json.arr (a.inputs.map Json.str).toArray),
    ("outputs", Json.arr (a.outputs.map Json.str).toArray),
    ("lines", Json.arr ((a.body.lines (multi impl) 0).map lineJson).toArray),
    ("metrics", metricsJson (impl.metrics a))]

def subgraphJson (g : Subgraph) : Json :=
  Json.mkObj [("name", g.name), ("sizeParams", Json.arr (g.sizeParams.map Json.str).toArray),
    ("bufParams", Json.arr (g.bufParams.map Json.str).toArray),
    ("lines", Json.arr ((g.body.lines (multi impl) 0).map lineJson).toArray)]

/-- IR names whose IRs differ. -/
def hashErrors : List String :=
  ((info.irs.map (·.name)).eraseDups.filter fun n =>
    ((info.irs.filter (·.name == n)).map (·.hash)).eraseDups.length > 1).map
    (s!"IR {·}: two IRs with this name have different meanings")

/-! ### LaTeX -/

def esc (s : String) : String :=
  (s.toList.filter fun c => c.isAlphanum || c == ' ' || c == '(' || c == ')' || c == '-')|> String.ofList

def latexAlgorithm (caption : String) (lines : List Line) : String :=
  "\\begin{algorithm}[H]\n\\caption{" ++ caption ++ "}\n\\begin{algorithmic}[1]\n" ++
    Line.latexLines lines ++ "\\end{algorithmic}\n\\end{algorithm}\n\n"

/-- Lean source in a `verbatim` block. A line that would end the block is dropped. -/
def latexCode (s : String) : String :=
  let ls := (s.splitOn "\n").filter fun l => !(l.trimAscii.toString.startsWith "\\end{verbatim}")
  "\\begin{verbatim}\n" ++ "\n".intercalate ls ++ "\n\\end{verbatim}\n\n"

def latexDocument : String :=
  let algs := String.join (impl.algorithms.map fun a =>
    latexAlgorithm ("\\textsc{" ++ esc a.name ++ "}") (a.body.lines (multi impl) 0))
  let subs := String.join (impl.subgraphs.map fun g =>
    latexAlgorithm ("Subgraph $\\mathsf{" ++ Math.safeName g.name ++ "}$") (g.body.lines (multi impl) 0))
  let irs := String.join ((irGroups impl).map fun (o, _) =>
    "\\paragraph{IR $\\mathsf{" ++ Math.safeName o.ir.name ++ "}$}\n" ++
      latexCode (irInfo info o.ir.name).source)
  let defs := String.join (info.defs.map fun d =>
    "\\paragraph{" ++ esc d.name ++ "}\n" ++ latexCode d.source)
  let sizes := String.join (impl.sizes.map fun (x, e) =>
    "  $" ++ (Math.ident x).latex ++ " = " ++ e.math.latex ++ "$\\\\\n")
  let irCosts := String.join (impl.ops.map fun o =>
    "  $\\mathsf{" ++ Math.safeName o.ir.name ++ "}$ " ++ esc o.impl.label ++ " & $" ++
    (Math.commas (o.ir.params.map Math.ident)).latex ++
    "$ & $" ++ (Math.row [Math.ident "\\Theta", Math.paren o.impl.cost.math]).latex ++ "$ & $" ++
    (Rate.optMath (irOrderAt impl o)).latex ++ "$\\\\\n")
  let metrics := String.join (impl.report.map fun (n, _, o) =>
    "  \\textsc{" ++ esc n ++ "} & $" ++ (Rate.optMath o.work).latex ++ "$ & $" ++
    (Rate.optMath o.latency).latex ++ "$ & $" ++ (Rate.optMath o.irSum).latex ++ "$\\\\\n")
  "\\documentclass{article}\n\\usepackage{amsmath,amssymb}\n\\usepackage{algorithm}\n" ++
  "\\usepackage{algpseudocode}\n" ++
  "\\begin{document}\n\\title{" ++ esc impl.name ++ "}\n\\date{}\n\\maketitle\n\n" ++
  "Generated by SigabaNeo from the implementation graph. Sections 1 to 3 are reviewed; " ++
  "Section 4 is computed. The IRs and the definitions they use are Lean code.\n\n" ++
  "\\section{Sizes}\n" ++ sizes ++ "\n" ++
  "\\section{Algorithms}\n" ++ algs ++ subs ++
  "\\section{IRs}\n" ++ irs ++ defs ++
  "\\section{Costs}\n\\begin{tabular}{llll}\nIR and implementation & sizes & cost & at use\\\\\n\\hline\n" ++ irCosts ++
  "\\end{tabular}\n\n\\begin{tabular}{llll}\nalgorithm & $W$ & $L$ & $S$\\\\\n\\hline\n" ++ metrics ++
  "\\end{tabular}\n\\end{document}\n"

/-- The full report. -/
def json : Json :=
  Json.mkObj [
    ("schema", "sigaba-graph-report/2"),
    ("name", impl.name),
    ("vocabulary", impl.vocabulary),
    ("errors", Json.arr ((impl.errors ++ hashErrors info).map Json.str).toArray),
    ("assumptions", Json.arr (impl.assumptions.map Json.str).toArray),
    ("sizes", Json.arr (impl.sizes.map fun (x, e) =>
      Json.mkObj [("name", x), ("math", mathJson (Math.row [Math.ident x, Math.op "=", e.math])),
        ("expr", e.json)]).toArray),
    ("algorithms", Json.arr (impl.algorithms.map (algorithmJson impl)).toArray),
    ("subgraphs", Json.arr (impl.subgraphs.map (subgraphJson impl)).toArray),
    ("irs", Json.arr ((irGroups impl).map (irJson impl info)).toArray),
    ("definitions", Json.arr (info.defs.map fun d =>
      Json.mkObj [("name", d.name), ("source", d.source)]).toArray),
    ("latex", latexDocument impl info)]

end

/-! ### Reading the environment -/

section Meta

open Lean Meta Elab Command

/-- Roots of the modules whose constants are identified by name: Lean and its libraries. The
trusted base is identified by name too. -/
def externalRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Cslib, `Aesop, `Qq, `Plausible,
    `ProofWidgets, `ImportGraph, `LeanSearchClient]

/-- Whether a constant stands for itself in hashes and is shown by name only. -/
def isExternal (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    externalRoots.contains m.getRoot || (`SigabaNeo.Trusted).isPrefixOf m ||
      m == `SigabaNeo

/-- The hashes of the submission's constants, and the order in which they were first used. -/
structure HashState where
  hashes : Std.HashMap Name String := {}
  order : Array Name := #[]

abbrev HashM := StateRefT HashState MetaM

mutual
/-- The canonical form of an expression. -/
partial def canon (e : Expr) : HashM String := do
  match e with
  | .bvar i => return s!"#{i}"
  | .fvar _ | .mvar _ => return "?"
  | .sort u => return s!"S({u})"
  | .const c us =>
    if isExternal (← getEnv) c then return s!"{c}.\{{us}}"
    else return "<" ++ (← constHash c) ++ ">"
  | .app f a =>
    -- A field of an IR is read through to its value, so `{ X with name := … }` hashes like `X`.
    if let .const fn _ := e.getAppFn then
      if (``IR).isPrefixOf fn && !e.hasLooseBVars then
        if let some info ← getProjectionFnInfo? fn then
          if e.getAppNumArgs == info.numParams + 1 then
            let v ← whnf e.appArg!
            if v.isAppOfArity ``IR.mk 7 then
              return ← canon (v.getArg! (info.numParams + info.i))
    return s!"({← canon f} {← canon a})"
  | .lam _ t b _ => return s!"λ{← canon t}.{← canon b}"
  | .forallE _ t b _ => return s!"∀{← canon t}.{← canon b}"
  | .letE _ t v b _ => return s!"let {← canon t}:={← canon v};{← canon b}"
  | .lit (.natVal n) => return toString n
  | .lit (.strVal s) => return s.quote
  | .mdata _ e => canon e
  | .proj s i e => return s!"{s}.{i}({← canon e})"

/-- The hash of a constant of the submission: its value, or its type for a theorem or an opaque
constant. -/
partial def constHash (c : Name) : HashM String := do
  if let some h := (← get).hashes[c]? then return h
  modify fun s => { s with hashes := s.hashes.insert c s!"rec:{c}" }
  let info ← getConstInfo c
  let body ← match info with
    | .defnInfo d => canon d.value
    | .thmInfo t => return s!"thm:{← canon t.type}"
    | _ => pure s!"{c}"
  let h := hex (fnv1a body)
  modify fun s => { s with hashes := s.hashes.insert c h, order := s.order.push c }
  return h
end

/-- The Lean source of a declaration, or its pretty-printed value if the source is not found. -/
def sourceOf (c : Name) : MetaM String := do
  let env ← getEnv
  let fromFile : MetaM (Option String) := do
    let some ranges ← findDeclarationRanges? c | return none
    let some i := env.getModuleIdxFor? c | return none
    let mod := env.header.moduleNames[i.toNat]!
    let some path ← (← getSrcSearchPath).findModuleWithExt "lean" mod | return none
    let text ← IO.FS.readFile path
    let lines := (text.splitOn "\n").toArray
    let r := ranges.range
    let body := lines.extract (r.pos.line - 1) r.endPos.line
    return some ("\n".intercalate body.toList)
  if let some s ← (try fromFile catch _ => pure none) then return s
  let info ← getConstInfo c
  let ty ← ppExpr info.type
  match info.value? with
  | some v => return s!"def {c} : {ty} :=\n  {← ppExpr v}"
  | none => return s!"{c} : {ty}"

/-- The `Op`s in an expression, following the submission's constants. -/
partial def findOps (e : Expr) : StateRefT (NameSet × Array (Expr × Expr)) MetaM Unit := do
  if e.isAppOfArity ``Op.mk 2 then
    modify fun (s, os) => (s, os.push (e.getArg! 0, e.getArg! 1))
    return
  match e with
  | .const c _ =>
    let env ← getEnv
    if !isExternal env c && !(← get).1.contains c then
      modify fun (s, os) => (s.insert c, os)
      if let some (.defnInfo d) := env.find? c then
        let ty ← whnf d.type
        unless ty.isConstOf ``IR || ty.isAppOf ``Impl do findOps d.value
  | .app f a => findOps f; findOps a
  | .lam _ t b _ | .forallE _ t b _ => findOps t; findOps b
  | .letE _ t v b _ => findOps t; findOps v; findOps b
  | .mdata _ x | .proj _ _ x => findOps x
  | _ => pure ()

/-- Evaluate a closed string-valued expression. -/
unsafe def evalString (e : Expr) : MetaM String := do
  let v ← whnf e
  if let .lit (.strVal s) := v then return s
  evalExpr String (mkConst ``String) v

/-- The facts of the environment about an implementation. -/
unsafe def envInfo (c : Name) : MetaM EnvInfo := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "{c} is not a definition"
  let ((), (_, ops)) ← (findOps d.value).run ({}, #[])
  let mut irs : Array IRInfo := #[]
  let mut impls : Array ImplInfo := #[]
  let mut order : Array Name := #[]
  for (ir, m) in ops.toList.eraseDups do
    let ir ← instantiateMVars ir
    let name ← evalString (mkApp (mkConst ``IR.name) ir)
    let label ← evalString (mkApp2 (mkConst ``Impl.label) ir m)
    let v ← whnf ir
    let parts := if v.isAppOfArity ``IR.mk 7 then v.getAppArgs.toList.drop 1 else [v]
    let (forms, st) ← (parts.mapM canon).run {}
    let hash := hex (fnv1a (" ".intercalate forms))
    -- The definitions shown with the IR: those its value and its own declaration use.
    let (_, st) ← (do if let some n := ir.constName? then discard (constHash n)).run st
    let env ← getEnv
    let used := st.order.toList.filter fun n =>
      !n.isInternal && !isMatcherCore env n && some n != ir.constName?
    order := order ++ used.toArray.filter (!order.contains ·)
    let irConst := ir.getAppFn.constName?
    let irSource ← match irConst with
      | some n => sourceOf n
      | none => pure (toString (← ppExpr ir))
    unless irs.any fun i => i.name == name && i.hash == hash do
      let cn := (irConst.map toString).getD ""
      irs := irs.push ⟨name, hash, cn, irSource, used.map toString⟩
    unless impls.any fun i => i.ir == name && i.label == label do
      let mc := m.getAppFn.constName?
      let src ← match mc with
        | some n => sourceOf n
        | none => pure (toString (← ppExpr m))
      let cn := (mc.map toString).getD ""
      impls := impls.push ⟨name, label, cn, src⟩
  let irConsts := irs.toList.map (·.const)
  let defs ← (order.toList.filter (!irConsts.contains ·.toString)).mapM fun n => do
    return ({ name := n.toString, source := ← sourceOf n } : DefInfo)
  return { irs := irs.toList, impls := impls.toList, defs }

/-- Expose executable definitions behind `noncomputable` graph declarations. In particular,
project the number of tapes and states before evaluating a machine's description length.
The transition function may depend on a classical choice of state numbering. -/
private def reportExpr (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let v ← Meta.transform e (pre := fun t => do
    if t.isAppOfArity ``IRMachine.descLen 1 then
      return .visit (← unfoldDefinition t)
    if t.isAppOfArity ``IRMachine.states 1 || t.isAppOfArity ``IRMachine.tapes 1 then
      if let some v ← reduceProj? (← unfoldDefinition t) then return .visit v
    if let some c := t.getAppFn.constName? then
      if isNoncomputable env c && !isExternal env c then
        if let some v ← unfoldDefinition? t then return .visit v
    return .continue)
  match Kernel.isDefEq env (← getLCtx) e v with
  | .ok true => return v
  | .ok false => throwError "the graph did not reduce definitionally"
  | .error err => throwError "{err.toMessageData (← getOptions)}"

/-- Evaluate exactly the graph declaration whose IR sources were inspected.
The command produces documentation and has no role in verifying a submission. -/
unsafe def implementationJson (c : Name) : MetaM Json := do
  let info ← envInfo c
  let e ← reportExpr (mkConst c)
  let impl ← evalExpr Implementation (mkConst ``Implementation) e
  for op in impl.ops do
    let ir := irInfo info op.ir.name
    if ir.hash.isEmpty || ir.source.trimAscii.isEmpty then
      throwError "missing hash or definition for IR {op.ir.name}"
    if (implInfo info op).source.trimAscii.isEmpty then
      throwError "missing definition for implementation {op.ir.name}.{op.impl.label}"
  return json impl info

/-- `#graph_report I` prints the report of the implementation `I` as one line of JSON. -/
elab "#graph_report " i:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  let report ← liftTermElabM <| unsafe implementationJson c
  IO.println report.compress

end Meta

end SigabaNeo.Graph.Report
