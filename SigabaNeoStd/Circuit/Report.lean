import SigabaNeo.Trusted.Circuit
import Lean

/-!
# Reports

Everything a reviewer reads about an implementation is generated here from its Lean data
(`docs/CIRCUIT.md`): the JSON from which `sigaba circuit` builds the LaTeX and web documents,
the Component table and its diff. The command `#circuit_report I` prints the report of the
implementation `I` as one line of JSON.

**Meanings are Lean code.** A Component's precondition and meaning are Lean functions. The report shows
the Lean source of the declaration of every Component, and of every definition of the submission it
uses, as written; the definitions of Lean, Mathlib and the trusted base are shown by name only.

**Identity of Components.** A Component is identified by the hash of its value without its name: the
parameters, ports, randomness, precondition and meaning. In the hash, a constant of Lean, its
libraries or the trusted base stands for itself, and every other constant is replaced by the hash
of its own value, so renaming a Component or any definition it uses changes no hash, and changing any
of them does. Binder names do not enter the hash, and a field of
a Component is read through to its value. Implementations (labels and costs) are left out,
so they show up as implementation-only changes in the diff. Two Components with one name and different
hashes are an error of the report. The hash is FNV-1a (64 bits) of the canonical form.
-/

namespace SigabaNeo.Circuit.Report

open Lean (Json)

/-! ### Hashes -/

def fnv1a (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def hex (h : UInt64) : String :=
  let s := (Nat.toDigits 16 h.toNat)|> String.ofList
  String.ofList (List.replicate (16 - s.length) '0') ++ s

/-! ### What the elaborator finds -/

/-- A Component as found in the Lean environment. -/
structure ComponentInfo where
  name : String
  hash : String
  /-- The Lean constant of the Component, if the call names one. -/
  const : String := ""
  /-- The Lean source of its declaration. -/
  source : String := ""
  /-- The definitions of the submission it uses, by Lean name. -/
  uses : List String := []
  deriving Inhabited, Repr

/-- An implementation as found in the Lean environment. -/
structure ImplInfo where
  component : String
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
  components : List ComponentInfo := []
  impls : List ImplInfo := []
  defs : List DefInfo := []
  deriving Inhabited

/-! ### JSON -/

def _root_.SigabaNeo.Size.json : Size → Json
  | .const n => Json.mkObj [("k", "const"), ("n", n)]
  | .kappa => Json.mkObj [("k", "kappa")]
  | .var x => Json.mkObj [("k", "var"), ("x", x)]
  | .add a b => Json.mkObj [("k", "add"), ("a", a.json), ("b", b.json)]
  | .mul a b => Json.mkObj [("k", "mul"), ("a", a.json), ("b", b.json)]
  | .clog2 a => Json.mkObj [("k", "clog2"), ("a", a.json)]
  | .pow2 a => Json.mkObj [("k", "pow2"), ("a", a.json)]
  | .nthRoot q a => Json.mkObj [("k", "nthRoot"), ("q", q), ("a", a.json)]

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

/-- The Components, each with its implementations, in order of first use. -/
def componentGroups : List (Op × List Op) :=
  let names := (impl.ops.map (·.component.name)).eraseDups
  names.filterMap fun n => match impl.ops.filter (·.component.name == n) with
    | o :: os => some (o, o :: os)
    | [] => none

/-- The Components with several implementations, whose calls show the label. -/
def multi : List String := (componentGroups impl).filterMap fun (o, os) =>
  if os.length > 1 then some o.component.name else none

/-- The larger of two certified orders. -/
def maxRate : Option Rate → Option Rate → Option Rate
  | some a, some b => some (Rate.max a b)
  | _, _ => none

/-- The order of an implementation's cost at the sizes actually passed, over its call sites. -/
def componentOrderAt (o : Op) : Option Rate :=
  let sites := impl.algorithms.flatMap fun a =>
    ((impl.body a).sites impl).filter (Op.same o ·.1) |>.map (·.2.order)
  match sites with
  | [] => none
  | s :: ss => ss.foldl maxRate s

/-- The places that use a Component: algorithm and line number (from 1). -/
def uses (name : String) : List Json :=
  impl.algorithms.flatMap fun a =>
    (a.body.lines (multi impl) 0).zipIdx.filterMap fun (l, k) =>
      if l.links.contains name then some (Json.mkObj [("algorithm", a.name), ("line", (k + 1 : ℕ))])
      else none

def portJson (p : Port) : Json :=
  Json.mkObj [("name", p.name), ("count", mathJson p.count.math), ("width", mathJson p.width.math)]

def componentInfo (name : String) : ComponentInfo :=
  (info.components.find? (·.name == name)).getD { name, hash := "" }

def implInfo (o : Op) : ImplInfo :=
  (info.impls.find? fun i => i.component == o.component.name && i.label == o.impl.label).getD
    { component := o.component.name, label := o.impl.label }

def implJson (o : Op) : Json :=
  let i := implInfo info o
  Json.mkObj [("impl", o.impl.label), ("lean", i.const), ("source", i.source),
    ("cost", mathJson (Math.row [Math.ident "\\Theta", Math.paren o.impl.cost.math])),
    ("costExpr", o.impl.cost.json), ("orderAtUse", rateJson (componentOrderAt impl o))]

def componentJson (g : Op × List Op) : Json :=
  let d := g.1.component
  let i := componentInfo info d.name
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
    ("componentSum", sizeJson m.componentSum)]

def algorithmJson (a : Algorithm) : Json :=
  Json.mkObj [("name", a.name), ("inputs", Json.arr (a.inputs.map Json.str).toArray),
    ("outputs", Json.arr (a.outputs.map Json.str).toArray),
    ("lines", Json.arr ((a.body.lines (multi impl) 0).map lineJson).toArray),
    ("metrics", metricsJson (impl.metrics a))]

def subcircuitJson (g : Subcircuit) : Json :=
  Json.mkObj [("name", g.name), ("sizeParams", Json.arr (g.sizeParams.map Json.str).toArray),
    ("bufParams", Json.arr (g.bufParams.map Json.str).toArray),
    ("lines", Json.arr ((g.body.lines (multi impl) 0).map lineJson).toArray)]

/-- Component names whose Components differ. -/
def hashErrors : List String :=
  ((info.components.map (·.name)).eraseDups.filter fun n =>
    ((info.components.filter (·.name == n)).map (·.hash)).eraseDups.length > 1).map
    (s!"Component {·}: two Components with this name have different meanings")

/-- The full report. -/
def json : Json :=
  Json.mkObj [
    ("schema", "sigaba-circuit-report/3"),
    ("name", impl.name),
    ("vocabulary", impl.vocabulary),
    ("errors", Json.arr ((impl.errors ++ hashErrors info).map Json.str).toArray),
    ("assumptions", Json.arr (impl.assumptions.map Json.str).toArray),
    ("sizes", Json.arr (impl.sizes.map fun (x, e) =>
      Json.mkObj [("name", x), ("math", mathJson (Math.row [Math.ident x, Math.op "=", e.math])),
        ("expr", e.json)]).toArray),
    ("algorithms", Json.arr (impl.algorithms.map (algorithmJson impl)).toArray),
    ("subcircuits", Json.arr (impl.subcircuits.map (subcircuitJson impl)).toArray),
    ("components", Json.arr ((componentGroups impl).map (componentJson impl info)).toArray),
    ("definitions", Json.arr (info.defs.map fun d =>
      Json.mkObj [("name", d.name), ("source", d.source)]).toArray),
    ("paper", Json.mkObj [("mode", "trace"), ("pages", Json.arr #[])])]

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
    -- A field of a Component is read through to its value, so `{ X with name := … }` hashes like `X`.
    if let .const fn _ := e.getAppFn then
      if (``Component).isPrefixOf fn && !e.hasLooseBVars then
        if let some info ← getProjectionFnInfo? fn then
          if e.getAppNumArgs == info.numParams + 1 then
            let v ← whnf e.appArg!
            if v.isAppOfArity ``Component.mk 7 then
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
        unless ty.isConstOf ``Component || ty.isAppOf ``Impl do findOps d.value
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
unsafe def envInfo (c : Name) (checkSteps := false) : MetaM EnvInfo := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "{c} is not a definition"
  let ((), (_, ops)) ← (findOps d.value).run ({}, #[])
  let mut components : Array ComponentInfo := #[]
  let mut impls : Array ImplInfo := #[]
  let mut stepFns : Std.HashMap (String × String) Expr := {}
  let mut order : Array Name := #[]
  for (component, m) in ops.toList.eraseDups do
    let component ← instantiateMVars component
    let name ← evalString (mkApp (mkConst ``Component.name) component)
    let label ← evalString (mkApp2 (mkConst ``Impl.label) component m)
    -- Exact reports use this pair to identify a step function in a symbolic expression.
    if checkSteps then
      let fn := mkApp2 (mkConst ``Impl.steps) component m
      if let some other := stepFns[(name, label)]? then
        unless ← isDefEq other fn do
          throwError "ambiguous step function for {name}.{label}"
      stepFns := stepFns.insert (name, label) fn
    let v ← whnf component
    let parts := if v.isAppOfArity ``Component.mk 7 then v.getAppArgs.toList.drop 1 else [v]
    let (forms, st) ← (parts.mapM canon).run {}
    let hash := hex (fnv1a (" ".intercalate forms))
    -- The definitions shown with the Component: those its value and its own declaration use.
    let (_, st) ← (do if let some n := component.constName? then discard (constHash n)).run st
    let env ← getEnv
    let used := st.order.toList.filter fun n =>
      !n.isInternal && !isMatcherCore env n && some n != component.constName?
    order := order ++ used.toArray.filter (!order.contains ·)
    let componentConst := component.getAppFn.constName?
    let componentSource ← match componentConst with
      | some n => sourceOf n
      | none => pure (toString (← ppExpr component))
    unless components.any fun i => i.name == name && i.hash == hash do
      let cn := (componentConst.map toString).getD ""
      components := components.push ⟨name, hash, cn, componentSource, used.map toString⟩
    unless impls.any fun i => i.component == name && i.label == label do
      let mc := m.getAppFn.constName?
      let src ← match mc with
        | some n => sourceOf n
        | none => pure (toString (← ppExpr m))
      let cn := (mc.map toString).getD ""
      impls := impls.push ⟨name, label, cn, src⟩
  let componentConsts := components.toList.map (·.const)
  let defs ← (order.toList.filter (!componentConsts.contains ·.toString)).mapM fun n => do
    return ({ name := n.toString, source := ← sourceOf n } : DefInfo)
  return { components := components.toList, impls := impls.toList, defs }

/-- Expose executable definitions behind `noncomputable` circuit declarations. In particular,
project the number of tapes and states before evaluating a machine's description length.
The transition function may depend on a classical choice of state numbering. -/
def reportExpr (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let v ← Meta.transform e (pre := fun t => do
    if t.isAppOfArity ``ComponentMachine.descLen 1 then
      return .visit (← unfoldDefinition t)
    if t.isAppOfArity ``ComponentMachine.states 1 || t.isAppOfArity ``ComponentMachine.tapes 1 then
      if let some v ← reduceProj? (← unfoldDefinition t) then return .visit v
    if let some c := t.getAppFn.constName? then
      if isNoncomputable env c && !isExternal env c then
        if let some v ← unfoldDefinition? t then return .visit v
    return .continue)
  match Kernel.isDefEq env (← getLCtx) e v with
  | .ok true => return v
  | .ok false => throwError "the circuit did not reduce definitionally"
  | .error err => throwError "{err.toMessageData (← getOptions)}"

/-- Evaluate exactly the circuit declaration whose Component sources were inspected.
The command produces documentation and has no role in verifying a submission. -/
unsafe def loadImplementation (c : Name) (checkSteps := false) : MetaM (Implementation × EnvInfo) := do
  let info ← envInfo c checkSteps
  let e ← reportExpr (mkConst c)
  let impl ← evalExpr Implementation (mkConst ``Implementation) e
  for op in impl.ops do
    let component := componentInfo info op.component.name
    if component.hash.isEmpty || component.source.trimAscii.isEmpty then
      throwError "missing hash or definition for Component {op.component.name}"
    if (implInfo info op).source.trimAscii.isEmpty then
      throwError "missing definition for implementation {op.component.name}.{op.impl.label}"
  return (impl, info)

unsafe def implementationJson (c : Name) : MetaM Json := do
  let (impl, info) ← loadImplementation c
  return json impl info

/-- `#circuit_report I` prints the report of the implementation `I` as one line of JSON. -/
elab "#circuit_report " i:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  let report ← liftTermElabM <| unsafe implementationJson c
  IO.println report.compress

end Meta

end SigabaNeo.Circuit.Report
