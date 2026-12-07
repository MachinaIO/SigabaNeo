/-
UNTRUSTED. Structured claim inspection for the DAG verifier (`docs/RESEARCH_PROTOCOL_V2.md`, §2.3).

`#sigaba_neo_platform_inspect "Definitions.Def_X" "out.json"` inspects every closed `Prop`
definition declared in a `Definitions.*` module and extracts structured metadata when its body
matches one of the trusted forms:

* `submission`: `Spec P R u ∧ u.Valid (Registry.initial as)`
* `attack`: `Assumption.Attack a p c`
* `attack_family`: `∀ …, Assumption.Attack a _ _`
* `refute_premise`: `¬ Assumption.HardAt a p k` (or `¬ Registry.HardAt R n p k` / `¬ Premise.Holds d`)

It also reports every closed `Prop` constant declared in the module and which of them are
referenced in the body or type of another non-internal constant in the same module (for gate rule
R3).
-/
import Lean
import SigabaNeo.Trusted.Check
import SigabaNeo.Platform.SemanticId

open Lean Meta

namespace SigabaNeo.Platform.Inspect

open SigabaNeo.Check (moduleOf?)
open SigabaNeo.Platform.Semantic (closure serAll unitOf proofMark)

private def nmSpec : Name := `SigabaNeo.Spec
private def nmValid : Name := `SigabaNeo.Submission.Valid
private def nmInitial : Name := `SigabaNeo.Registry.initial
private def nmAttack : Name := `SigabaNeo.Assumption.Attack
private def nmHardAt : Name := `SigabaNeo.Assumption.HardAt
private def nmRegHardAt : Name := `SigabaNeo.Registry.HardAt
private def nmPremHolds : Name := `SigabaNeo.Premise.Holds
private def nmPremMk : Name := `SigabaNeo.Premise.mk
private def nmPropIndex : Name := `SigabaNeo.Primitive.PropIndex
private def nmSubDeps : Name := `SigabaNeo.Submission.deps
private def nmSubN : Name := `SigabaNeo.Submission.N

/-- Is `n` a valid closed `Prop` definition declared in a `Definitions.*` module? -/
def isClosedPropDef (n : Name) : CoreM Bool := do
  if n.isInternal then return false
  let env ← getEnv
  match env.find? n with
  | some (.defnInfo v) =>
    if (moduleOf? env n).any (·.getRoot == `Definitions) &&
       v.levelParams.isEmpty &&
       v.type == .sort .zero then
      return (← getReducibilityStatus n) != .irreducible
    else return false
  | _ => return false

/-- Serialize a list of labelled expressions into semantic JSON (`root` + `units`) that
`python/dag.py:semantic_id` hashes into a 64-hex ID. Only expands constants from `Definitions.*`
(pinned core/std/Mathlib constants are treated as opaque leaves for speed). -/
def exprSemantic (header : String) (es : List (String × Expr)) : MetaM Json := do
  let env ← getEnv
  let (rootForm, rootConsts) ← serAll [] header es
  let mut out : Std.HashMap String (String × Array String) := {}
  let mut todo := rootConsts.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if n == proofMark then continue
    let key := unitOf env n
    if out.contains key then continue
    let inDefs := (moduleOf? env n).any (·.getRoot == `Definitions)
    if !inDefs then
      out := out.insert key (s!"ext {key}", #[])
      continue
    let (form, consts) ← SigabaNeo.Platform.Semantic.unitForm env key n
    let refs := consts.toList.filter (· != proofMark) |>.map (unitOf env)
      |>.filter (· != key) |>.eraseDups |>.toArray.qsort (· < ·)
    out := out.insert key (form, refs)
    todo := consts.toList ++ todo
  let rootRefs := rootConsts.toList.filter (· != proofMark) |>.map (unitOf env) |>.eraseDups
    |>.toArray.qsort (· < ·)
  let unitJson := out.toList.map fun (k, (f, r)) =>
    (k, Json.mkObj [("form", Json.str f), ("refs", Json.arr (r.map Json.str))])
  return Json.mkObj [
    ("kind", Json.str header),
    ("root", Json.mkObj [("form", Json.str rootForm), ("refs", Json.arr (rootRefs.map Json.str))]),
    ("units", Json.mkObj unitJson)]

/-- Safely evaluate a closed `Nat` expression (handles literals, `OfNat`, `Nat.add/mul/pow/sub`,
`HAdd/HMul/HPow/HSub`, `Nat.succ`, `Nat.zero`, and unfolding definitions). -/
partial def evalNatExpr (e : Expr) (fuel : Nat := 128) : MetaM (Option Nat) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => return some n
  | .const ``Nat.zero _ => return some 0
  | .const n _ =>
    let env ← getEnv
    match env.find? n with
    | some (.defnInfo v) => evalNatExpr v.value (fuel - 1)
    | _ => return none
  | _ =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match fn with
    | .const ``Nat.succ _ =>
      if h : args.size = 1 then
        return (← evalNatExpr args[0] (fuel - 1)).map (· + 1)
      else return none
    | .const ``OfNat.ofNat _ =>
      if args.size >= 2 then evalNatExpr args[1]! (fuel - 1) else return none
    | .const ``Nat.add _ =>
      if args.size == 2 then
        match ← evalNatExpr args[0]! (fuel - 1), ← evalNatExpr args[1]! (fuel - 1) with
        | some a, some b => return some (a + b)
        | _, _ => return none
      else return none
    | .const ``Nat.mul _ =>
      if args.size == 2 then
        match ← evalNatExpr args[0]! (fuel - 1), ← evalNatExpr args[1]! (fuel - 1) with
        | some a, some b => return some (a * b)
        | _, _ => return none
      else return none
    | .const ``Nat.sub _ =>
      if args.size == 2 then
        match ← evalNatExpr args[0]! (fuel - 1), ← evalNatExpr args[1]! (fuel - 1) with
        | some a, some b => return some (a - b)
        | _, _ => return none
      else return none
    | .const ``Nat.pow _ =>
      if args.size == 2 then
        match ← evalNatExpr args[0]! (fuel - 1), ← evalNatExpr args[1]! (fuel - 1) with
        | some a, some b =>
          if b <= 100000 then return some (a ^ b) else return none
        | _, _ => return none
      else return none
    | .const ``HAdd.hAdd _ =>
      if args.size == 6 then
        match ← evalNatExpr args[4]! (fuel - 1), ← evalNatExpr args[5]! (fuel - 1) with
        | some a, some b => return some (a + b)
        | _, _ => return none
      else return none
    | .const ``HMul.hMul _ =>
      if args.size == 6 then
        match ← evalNatExpr args[4]! (fuel - 1), ← evalNatExpr args[5]! (fuel - 1) with
        | some a, some b => return some (a * b)
        | _, _ => return none
      else return none
    | .const ``HSub.hSub _ =>
      if args.size == 6 then
        match ← evalNatExpr args[4]! (fuel - 1), ← evalNatExpr args[5]! (fuel - 1) with
        | some a, some b => return some (a - b)
        | _, _ => return none
      else return none
    | .const ``HPow.hPow _ =>
      if args.size == 6 then
        match ← evalNatExpr args[4]! (fuel - 1), ← evalNatExpr args[5]! (fuel - 1) with
        | some a, some b =>
          if b <= 100000 then return some (a ^ b) else return none
        | _, _ => return none
      else return none
    | _ =>
      -- Fallback: unfold head projection or definition once via whnf.
      let e' ← Meta.whnf e
      if e' != e then evalNatExpr e' (fuel - 1) else return none

/-- Unfold head definitions only until the head is one of `targets` (or no further head unfolding). -/
partial def unfoldUntil (targets : List Name) (e : Expr) (fuel : Nat := 16) : MetaM Expr := do
  if fuel == 0 then return e
  let e := e.consumeMData
  if let .const n _ := e.getAppFn.consumeMData then
    if targets.contains n then return e
    let env ← getEnv
    if let some (.defnInfo _) := env.find? n then
      if let some e' ← Meta.unfoldDefinition? e then
        return ← unfoldUntil targets e' (fuel - 1)
  return e

/-- Extract a Lean `List` expression into an `Array Expr`. -/
partial def extractList (e : Expr) (fuel : Nat := 256) : MetaM (Array Expr) := do
  if fuel == 0 then return #[]
  let e ← Meta.whnf e
  match e.getAppFn.consumeMData, e.getAppArgs with
  | .const ``List.nil _, _ => return #[]
  | .const ``List.cons _, args =>
    if args.size >= 3 then
      let hd := args[1]!
      let tl ← extractList args[2]! (fuel - 1)
      return #[hd] ++ tl
    else return #[]
  | _, _ => return #[]

/-- Normalize an assumption expression `as n` to its canonical assumption term. -/
def resolveAssumption (asExpr nExpr : Expr) : MetaM Expr := do
  let app := mkApp asExpr nExpr
  let reduced ← Meta.whnf app
  -- Keep a named Assumption constant if `whnf` reduced past one; check `unfoldDefinition?` once.
  let env ← getEnv
  if let .const c _ := app.getAppFn.consumeMData then
    if let some (.defnInfo _) := env.find? c then
      if let some step ← Meta.unfoldDefinition? app then
        let step' := step.headBeta
        if (step'.getAppFn.consumeMData).isConst then
          return step'
  return reduced

/-- Extract premises `[(a_sem, p_sem, k)]` from a `Submission P R` with initial map `asExpr`. -/
def extractPremises (P R u asExpr : Expr) : MetaM (Array Json) := do
  let mut out : Array Json := #[]
  let env ← getEnv
  -- Find `P.PropIndex` inductive constructors to enumerate all proposition indices.
  let propIdx ← Meta.whnf (mkApp (mkConst nmPropIndex) P)
  let depsFn := mkApp3 (mkConst nmSubDeps) P R u
  let mut idxTerms : Array Expr := #[]
  if let .const indName _ := propIdx.getAppFn.consumeMData then
    if let some (.inductInfo iv) := env.find? indName then
      for ctor in iv.ctors do
        if let some (.ctorInfo cv) := env.find? ctor then
          if cv.numFields == 0 then
            idxTerms := idxTerms.push (mkAppN (mkConst ctor) propIdx.getAppArgs)
  for idx in idxTerms do
    let listExpr ← Meta.whnf (mkApp depsFn idx)
    let items ← extractList listExpr
    for item in items do
      let itemW ← Meta.whnf item
      -- Premise.mk R n p k (args: #[R, n, p, k])
      let args := itemW.getAppArgs
      if itemW.getAppFn.consumeMData == mkConst nmPremMk && args.size == 4 then
        let nExpr := args[1]!
        let pExpr := args[2]!
        let kExpr := args[3]!
        let aExpr ← resolveAssumption asExpr nExpr
        let aSem ← exprSemantic "assumption" [("assumption", aExpr)]
        let pSem ← exprSemantic "assumption-param" [("assumption", aExpr), ("param", pExpr)]
        let kVal := (← evalNatExpr kExpr).map (fun n => Json.str (toString n)) |>.getD Json.null
        out := out.push (Json.mkObj [
          ("assumption_semantic", aSem),
          ("param_semantic", pSem),
          ("k", kVal)
        ])
  return out

/-- Inspect a single closed `Prop` definition body for structured claim metadata. -/
def inspectProp (name : Name) (body : Expr) : MetaM (Option Json) := do
  let e ← unfoldUntil [``And, ``Not, nmSpec, nmAttack, nmHardAt, nmRegHardAt, nmPremHolds] body
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs

  -- 1. Submission: `Spec P R u ∧ u.Valid (Registry.initial as)`
  if fn == mkConst ``And && args.size == 2 then
    let lhs ← unfoldUntil [nmSpec] args[0]!
    let rhs ← unfoldUntil [nmValid] args[1]!
    if lhs.getAppFn.consumeMData == mkConst nmSpec && lhs.getAppArgs.size == 3 &&
       rhs.getAppFn.consumeMData == mkConst nmValid && rhs.getAppArgs.size == 4 then
      let P := lhs.getAppArgs[0]!
      let R := lhs.getAppArgs[1]!
      let u := lhs.getAppArgs[2]!
      let H := rhs.getAppArgs[3]!
      let H' ← unfoldUntil [nmInitial] H
      let asExpr :=
        if H'.getAppFn.consumeMData == mkConst nmInitial && H'.getAppArgs.size == 2
        then some H'.getAppArgs[1]!
        else none
      let primSem ← exprSemantic "primitive-registry" [("primitive", P), ("registry", R)]
      let nExpr := mkApp3 (mkConst nmSubN) P R u
      let nVal := (← evalNatExpr nExpr).map (fun n => Json.str (toString n)) |>.getD Json.null
      let premises ← match asExpr with
        | some asE => extractPremises P R u asE
        | none => pure #[]
      return some (Json.mkObj [
        ("prop", Json.str name.toString),
        ("claim_kind", Json.str "submission"),
        ("primitive_semantic", primSem),
        ("submission", Json.str (toString u)),
        ("N", nVal),
        ("premises", Json.arr premises)
      ])

  -- 2. Concrete attack: `Assumption.Attack a p c`
  if fn == mkConst nmAttack && args.size == 3 then
    let aExpr := args[0]!
    let pExpr := args[1]!
    let cExpr := args[2]!
    let aSem ← exprSemantic "assumption" [("assumption", aExpr)]
    let pSem ← exprSemantic "assumption-param" [("assumption", aExpr), ("param", pExpr)]
    let cVal := (← evalNatExpr cExpr).map (fun n => Json.str (toString n)) |>.getD Json.null
    return some (Json.mkObj [
      ("prop", Json.str name.toString),
      ("claim_kind", Json.str "attack"),
      ("assumption_semantic", aSem),
      ("param_semantic", pSem),
      ("c", cVal)
    ])

  -- 3. Premise refutation: `¬ Assumption.HardAt a p k`
  if fn == mkConst ``Not && args.size == 1 then
    let inner ← unfoldUntil [nmHardAt] args[0]!
    if inner.getAppFn.consumeMData == mkConst nmHardAt && inner.getAppArgs.size == 3 then
      let aExpr := inner.getAppArgs[0]!
      let pExpr := inner.getAppArgs[1]!
      let kExpr := inner.getAppArgs[2]!
      let aSem ← exprSemantic "assumption" [("assumption", aExpr)]
      let pSem ← exprSemantic "assumption-param" [("assumption", aExpr), ("param", pExpr)]
      let kVal := (← evalNatExpr kExpr).map (fun n => Json.str (toString n)) |>.getD Json.null
      return some (Json.mkObj [
        ("prop", Json.str name.toString),
        ("claim_kind", Json.str "refute_premise"),
        ("assumption_semantic", aSem),
        ("param_semantic", pSem),
        ("k", kVal)
      ])

  -- 4. Parametric attack family: `∀ …, Assumption.Attack a _ _`
  let rec peelForalls : Expr → Option Expr
    | .mdata _ b => peelForalls b
    | .forallE _ _ b _ => peelForalls b
    | tail =>
      let tfn := tail.getAppFn.consumeMData
      let targs := tail.getAppArgs
      if tfn == mkConst nmAttack && targs.size == 3 && !targs[0]!.hasLooseBVars then
        some targs[0]!
      else none
  if e.isForall then
    if let some aExpr := peelForalls e then
      let aSem ← exprSemantic "assumption" [("assumption", aExpr)]
      return some (Json.mkObj [
        ("prop", Json.str name.toString),
        ("claim_kind", Json.str "attack_family"),
        ("assumption_semantic", aSem)
      ])

  return none

/-- Inspect every constant of a `Definitions.*` module. -/
def inspectModule (mod : Name) : MetaM Json := do
  let env ← getEnv
  let modConsts := env.constants.map₁.toList.toArray.filterMap fun (n, ci) =>
    if moduleOf? env n == some mod then some ci else none
  let mut props : Array Name := #[]
  for ci in modConsts do
    if ← isClosedPropDef ci.name then
      props := props.push ci.name
  props := props.qsort (·.toString < ·.toString)
  let propSet : NameSet := props.foldl (·.insert ·) {}
  -- Closed `Prop` constants referenced in the body/type of another non-internal constant in `mod`.
  let mut refd : NameSet := {}
  for ci in modConsts do
    if ci.name.isInternal then continue
    for u in ci.getUsedConstantsAsSet.toList do
      if u != ci.name && propSet.contains u then
        refd := refd.insert u
  let mut claims : Array Json := #[]
  for p in props do
    if let some (.defnInfo v) := env.find? p then
      if let some c ← inspectProp p v.value then
        claims := claims.push c
  return Json.mkObj [
    ("status", Json.str "OK"),
    ("module", Json.str mod.toString),
    ("props", Json.arr (props.map (Json.str ·.toString))),
    ("referenced_in_module", Json.arr ((refd.toList.mergeSort (·.toString < ·.toString)).toArray.map (Json.str ·.toString))),
    ("claims", Json.arr claims)
  ]

end SigabaNeo.Platform.Inspect
