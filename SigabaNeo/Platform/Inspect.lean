/-
UNTRUSTED. Structured claim inspection for the DAG verifier (`docs/RESEARCH_PROTOCOL_V2.md`, §2.3).

`#sigaba_neo_platform_inspect "Definitions.Def_X" "out.json"` inspects a `Definitions.*` module and
extracts:
* `props`: every closed `Prop` definition declared in the module
* `referenced_in_module`: closed `Prop` definitions referenced by another declaration in the module
* `declared_primitives`: canonical `(P, R)` semantic blobs for primitives/registries anchored here
* `declared_assumptions`: canonical `a` semantic blobs for `SigabaNeo.Assumption`s declared here
* `claims`: structured claim metadata when a closed `Prop` body matches a trusted form:
  - `submission`: `Spec P R u ∧ u.Valid (Registry.initial as)` with defeq `(P, R, u)`,
    `R = Registry.of as`, and complete premise extraction (including `Fin n` and enum `PropIndex`)
  - `attack`: `Assumption.Attack a p c` (plus computable initial strength `H0 = a.H p` when available)
  - `attack_family`: `∀ …, Assumption.Attack a _ _`
  - `refute_premise`: `¬ Assumption.HardAt a p k`
-/
import Lean
import SigabaNeo.Trusted.Check
import SigabaNeo.Platform.SemanticId

open Lean Meta

namespace SigabaNeo.Platform.Inspect

open SigabaNeo.Check (moduleOf?)
open SigabaNeo.Platform.Semantic (serAll unitOf proofMark)

private def nmSpec : Name := `SigabaNeo.Spec
private def nmValid : Name := `SigabaNeo.Submission.Valid
private def nmInitial : Name := `SigabaNeo.Registry.initial
private def nmRegOf : Name := `SigabaNeo.Registry.of
private def nmAttack : Name := `SigabaNeo.Assumption.Attack
private def nmHardAt : Name := `SigabaNeo.Assumption.HardAt
private def nmRegHardAt : Name := `SigabaNeo.Registry.HardAt
private def nmPremHolds : Name := `SigabaNeo.Premise.Holds
private def nmPremMk : Name := `SigabaNeo.Premise.mk
private def nmPropIndex : Name := `SigabaNeo.Primitive.PropIndex
private def nmSubDeps : Name := `SigabaNeo.Submission.deps
private def nmSubCost : Name := `SigabaNeo.Submission.cost
private def nmSubmission : Name := `SigabaNeo.Submission
private def nmPrimitive : Name := `SigabaNeo.Primitive
private def nmRegistry : Name := `SigabaNeo.Registry
private def nmAssumption : Name := `SigabaNeo.Assumption
private def nmAssumpMk : Name := `SigabaNeo.Assumption.mk
private def nmAssumpH : Name := `SigabaNeo.Assumption.H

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

/-- Serialize labelled expressions into semantic JSON (`root` + `units`) that
`python/dag.py:semantic_id` hashes into a 64-hex ID. Expands `Definitions.*` constants only. -/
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

/-- Internal heuristic evaluator for closed `Nat` expressions; overloaded operators (`OfNat`,
    `HAdd`, `HMul`, `HSub`, `HPow`) verify their candidate numeral against `e` by definitional
    equality and fall back to `whnf` reduction if a custom instance disagrees. -/
partial def evalNatExprRaw (e : Expr) (fuel : Nat := 128) : MetaM (Option Nat) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  let checkOrWhnf (cand : Option Nat) : MetaM (Option Nat) := do
    if let some n := cand then
      if ← Meta.isDefEq e (mkNatLit n) then
        return some n
    let e' ← Meta.whnf e
    if e' != e then evalNatExprRaw e' (fuel - 1) else return none
  match e with
  | .lit (.natVal n) => return some n
  | .const ``Nat.zero _ => return some 0
  | .const n _ =>
    let env ← getEnv
    match env.find? n with
    | some (.defnInfo v) => evalNatExprRaw v.value (fuel - 1)
    | _ => return none
  | _ =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match fn with
    | .const ``Nat.succ _ =>
      if h : args.size = 1 then
        return (← evalNatExprRaw args[0] (fuel - 1)).map (· + 1)
      else return none
    | .const ``OfNat.ofNat _ =>
      let cand ← if args.size >= 2 then evalNatExprRaw args[1]! (fuel - 1) else pure none
      checkOrWhnf cand
    | .const ``Nat.add _ =>
      if args.size == 2 then
        match ← evalNatExprRaw args[0]! (fuel - 1), ← evalNatExprRaw args[1]! (fuel - 1) with
        | some a, some b => return some (a + b)
        | _, _ => return none
      else return none
    | .const ``Nat.mul _ =>
      if args.size == 2 then
        match ← evalNatExprRaw args[0]! (fuel - 1), ← evalNatExprRaw args[1]! (fuel - 1) with
        | some a, some b => return some (a * b)
        | _, _ => return none
      else return none
    | .const ``Nat.sub _ =>
      if args.size == 2 then
        match ← evalNatExprRaw args[0]! (fuel - 1), ← evalNatExprRaw args[1]! (fuel - 1) with
        | some a, some b => return some (a - b)
        | _, _ => return none
      else return none
    | .const ``Nat.pow _ =>
      if args.size == 2 then
        match ← evalNatExprRaw args[0]! (fuel - 1), ← evalNatExprRaw args[1]! (fuel - 1) with
        | some a, some b =>
          if b <= 100000 then return some (a ^ b) else return none
        | _, _ => return none
      else return none
    | .const ``HAdd.hAdd _ =>
      if args.size == 6 then
        let isStd ← Meta.isDefEq (mkApp4 fn args[0]! args[1]! args[2]! args[3]!) (mkConst ``Nat.add)
        if isStd then
          match ← evalNatExprRaw args[4]! (fuel - 1), ← evalNatExprRaw args[5]! (fuel - 1) with
          | some a, some b => return some (a + b)
          | _, _ => return none
        else
          let e' ← Meta.whnf e
          if e' != e then evalNatExprRaw e' (fuel - 1) else return none
      else return none
    | .const ``HMul.hMul _ =>
      if args.size == 6 then
        let isStd ← Meta.isDefEq (mkApp4 fn args[0]! args[1]! args[2]! args[3]!) (mkConst ``Nat.mul)
        if isStd then
          match ← evalNatExprRaw args[4]! (fuel - 1), ← evalNatExprRaw args[5]! (fuel - 1) with
          | some a, some b => return some (a * b)
          | _, _ => return none
        else
          let e' ← Meta.whnf e
          if e' != e then evalNatExprRaw e' (fuel - 1) else return none
      else return none
    | .const ``HSub.hSub _ =>
      if args.size == 6 then
        let isStd ← Meta.isDefEq (mkApp4 fn args[0]! args[1]! args[2]! args[3]!) (mkConst ``Nat.sub)
        if isStd then
          match ← evalNatExprRaw args[4]! (fuel - 1), ← evalNatExprRaw args[5]! (fuel - 1) with
          | some a, some b => return some (a - b)
          | _, _ => return none
        else
          let e' ← Meta.whnf e
          if e' != e then evalNatExprRaw e' (fuel - 1) else return none
      else return none
    | .const ``HPow.hPow _ =>
      if args.size == 6 then
        let isStd ← Meta.isDefEq (mkApp4 fn args[0]! args[1]! args[2]! args[3]!) (mkConst ``Nat.pow)
        if isStd then
          match ← evalNatExprRaw args[4]! (fuel - 1), ← evalNatExprRaw args[5]! (fuel - 1) with
          | some a, some b =>
            if b <= 100000 then return some (a ^ b) else return none
          | _, _ => return none
        else
          let e' ← Meta.whnf e
          if e' != e then evalNatExprRaw e' (fuel - 1) else return none
      else return none
    | _ =>
      if let some e' ← Meta.reduceProj? e then
        if e' != e then return ← evalNatExprRaw e' (fuel - 1)
      if let some e' ← Meta.unfoldDefinition? e then
        let e'' := e'.consumeMData.headBeta
        if e'' != e then return ← evalNatExprRaw e'' (fuel - 1)
      let e' ← Meta.whnf e
      if e' != e then evalNatExprRaw e' (fuel - 1) else return none

/-- Safely evaluate a closed `Nat` expression. Every `HAdd`/`HMul`/`HSub`/`HPow` node already
verifies that its operator is definitionally equal to `Nat.add`/`mul`/`sub`/`pow` (so large
powers such as `2^677` or `2^16384` evaluate soundly without hitting kernel reduction limits),
and small results are additionally cross-checked with `Meta.isDefEq`. -/
def evalNatExpr (e : Expr) (fuel : Nat := 128) : MetaM (Option Nat) := do
  match ← evalNatExprRaw e fuel with
  | some n =>
    if n < (1 <<< 128) then
      if ← Meta.isDefEq e (mkNatLit n) then return some n else return none
    else
      return some n
  | none => return none

/-- Unfold head definitions and zeta-reduce `let` bindings until the head is one of `targets`. -/
partial def unfoldUntil (targets : List Name) (e : Expr) (fuel : Nat := 32) : MetaM Expr := do
  if fuel == 0 then return e
  let e := e.consumeMData.headBeta
  if let .letE _ _ v b _ := e then
    return ← unfoldUntil targets (b.instantiate1 v) (fuel - 1)
  if let .const n _ := e.getAppFn.consumeMData then
    if targets.contains n then return e
    let env ← getEnv
    if let some (.defnInfo _) := env.find? n then
      if let some e' ← Meta.unfoldDefinition? e then
        return ← unfoldUntil targets e' (fuel - 1)
  return e

/-- Strictly extract a Lean `List` expression into `Option (Array Expr)`; returns `none` if the
list spine cannot be completely reduced to `nil`/`cons`. -/
partial def extractListStrict (e : Expr) (fuel : Nat := 4096) : MetaM (Option (Array Expr)) := do
  if fuel == 0 then return none
  let e ← Meta.whnf e
  match e.getAppFn.consumeMData, e.getAppArgs with
  | .const ``List.nil _, _ => return some #[]
  | .const ``List.cons _, args =>
    if args.size >= 3 then
      let hd := args[1]!
      let some tl ← extractListStrict args[2]! (fuel - 1) | return none
      return some (#[hd] ++ tl)
    else return none
  | _, _ => return none

/-- Enumerate every value of `P.PropIndex` (`Fin n`, finite enum inductives with all-nullary ctors,
`Unit`/`PUnit`/`Bool`). Returns `none` if the index type cannot be completely enumerated. -/
def enumeratePropIndex (propIdx : Expr) : MetaM (Option (Array Expr)) := do
  let ty ← Meta.whnf propIdx
  let fn := ty.getAppFn.consumeMData
  let args := ty.getAppArgs
  -- Case 1: `Fin n` with concrete `n : Nat`
  if fn == mkConst ``Fin && args.size == 1 then
    let some m ← evalNatExpr args[0]! | return none
    if m > 4096 then return none
    let nExpr := mkNatLit m
    let mut elems : Array Expr := #[]
    for i in List.range m do
      let pf := mkApp4 (mkConst ``Nat.lt_of_sub_eq_succ) nExpr (mkNatLit i) (mkNatLit (m - i - 1))
                  (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit (m - i)))
      elems := elems.push (mkApp3 (mkConst ``Fin.mk) nExpr (mkNatLit i) pf)
    return some elems
  -- Case 2: Finite inductive type whose constructors are all nullary (including `Unit`, `Bool`, enums)
  let env ← getEnv
  if let .const indName us := fn then
    if let some (.inductInfo iv) := env.find? indName then
      if iv.numIndices != 0 then return none
      let mut elems : Array Expr := #[]
      for ctor in iv.ctors do
        let some (.ctorInfo cv) := env.find? ctor | return none
        if cv.numFields != 0 then return none
        elems := elems.push (mkAppN (mkConst ctor us) args)
      return some elems
  return none

/-- Canonicalize an assumption expression by unfolding transparent aliases (e.g. `def aliasA := demoA`)
without unfolding a concrete `Assumption` definition into `Assumption.mk ...`. -/
def canonAssumption (aExpr : Expr) : MetaM Expr := do
  let mut e := aExpr.consumeMData.headBeta
  for _ in [:16] do
    e := e.consumeMData.headBeta
    if let .letE _ _ v b _ := e then
      e := b.instantiate1 v
      continue
    if let some e' ← Meta.reduceProj? e then
      e := e'
      continue
    let fn := e.getAppFn.consumeMData
    if fn.isConst then
      if let .reduced e' ← Meta.reduceMatcher? e then
        e := e'
        continue
      let some e' ← Meta.unfoldDefinition? e | break
      let e'' := e'.consumeMData.headBeta
      if e''.getAppFn.consumeMData == mkConst nmAssumpMk then
        break
      e := e''
      continue
    else
      let e' ← Meta.whnf e
      if e' == e then break
      e := e'
  return e

/-- Canonicalize an assumption parameter expression so aliases (e.g. `def paramAlias : Unit := ()`)
hash identically to their underlying value. -/
def canonParam (pExpr : Expr) : MetaM Expr := do
  try
    Meta.reduce pExpr (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  catch _ =>
    Meta.whnf pExpr

/-- Normalize an assumption lookup `as n` to the canonical `Assumption` expression. -/
def resolveAssumption (asExpr nExpr : Expr) : MetaM Expr :=
  canonAssumption (mkApp asExpr nExpr)

/-- Strictly extract ALL premises `[(a_sem, p_sem, k)]` from a `Submission P R` with initial map
`asExpr`. Returns `none` if `PropIndex` or any premise list/entry cannot be completely extracted. -/
def extractPremisesStrict (P R u asExpr : Expr) : MetaM (Option (Array Json)) := do
  let propIdx := mkApp (mkConst nmPropIndex) P
  let some idxTerms ← enumeratePropIndex propIdx | return none
  let depsFn := mkApp3 (mkConst nmSubDeps) P R u
  let mut out : Array Json := #[]
  for idx in idxTerms do
    let some items ← extractListStrict (mkApp depsFn idx) | return none
    for item in items do
      let itemW ← Meta.whnf item
      let args := itemW.getAppArgs
      -- `Premise.mk (R := R) n θ σ T`.
      if itemW.getAppFn.consumeMData != mkConst nmPremMk || args.size != 5 then
        return none
      let nExpr := args[1]!
      let pExpr := args[2]!
      let sigmaText := toString (← Meta.ppExpr args[3]!)
      let targetText := toString (← Meta.ppExpr args[4]!)
      let aExpr ← resolveAssumption asExpr nExpr
      let pCanon ← canonParam pExpr
      let aSem ← exprSemantic "assumption" [("assumption", aExpr)]
      let pSem ← exprSemantic "assumption-param" [("assumption", aExpr), ("param", pCanon)]
      let h0Opt ← try evalNatExpr (mkApp2 (mkConst nmAssumpH) aExpr pCanon) catch _ => pure none
      let mut pfields := [
        ("assumption_semantic", aSem),
        ("param_semantic", pSem),
        ("size", Json.str sigmaText),
        ("target", Json.str targetText)
      ]
      if let some h0 := h0Opt then
        pfields := pfields ++ [("H0", Json.str (toString h0))]
      out := out.push (Json.mkObj pfields)
  return some out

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
      let P' := rhs.getAppArgs[0]!
      let R' := rhs.getAppArgs[1]!
      let u' := rhs.getAppArgs[2]!
      let H := rhs.getAppArgs[3]!
      -- Require definitional equality of (P, R, u) across Spec and Valid.
      unless (← Meta.isDefEq P P') && (← Meta.isDefEq R R') && (← Meta.isDefEq u u') do
        return none
      -- Require `H` to be `Registry.initial as` for this exact registry `R = Registry.of as`.
      let H' ← unfoldUntil [nmInitial] H
      unless H'.getAppFn.consumeMData == mkConst nmInitial && H'.getAppArgs.size == 2 do
        return none
      let nameTy := H'.getAppArgs[0]!
      let asExpr := H'.getAppArgs[1]!
      unless ← Meta.isDefEq R (mkApp2 (mkConst nmRegOf) nameTy asExpr) do
        return none
      -- Require complete premise extraction. The claimed costs are reported, not ranked: Lean
      -- never compares submissions (docs/DSL.md, §10.4).
      let some premises ← extractPremisesStrict P R u asExpr | return none
      let costText ← try
          pure (toString (← Meta.ppExpr (← Meta.whnf (mkApp3 (mkConst nmSubCost) P R u))))
        catch _ => pure ""

      let primSem ← exprSemantic "primitive-registry" [("primitive", P), ("registry", R)]
      return some (Json.mkObj [
        ("prop", Json.str name.toString),
        ("claim_kind", Json.str "submission"),
        ("primitive_semantic", primSem),
        ("submission", Json.str (toString u)),
        ("N", Json.null),
        ("cost", Json.str costText),
        ("premises", Json.arr premises)
      ])

  -- 2. Concrete attack: `Assumption.Attack a p c`
  if fn == mkConst nmAttack && args.size == 3 then
    let aExpr ← canonAssumption args[0]!
    let pExpr ← canonParam args[1]!
    let cExpr := args[2]!
    let some cNat ← evalNatExpr cExpr | return none
    let aSem ← exprSemantic "assumption" [("assumption", aExpr)]
    let pSem ← exprSemantic "assumption-param" [("assumption", aExpr), ("param", pExpr)]
    let h0Opt ← try evalNatExpr (mkApp2 (mkConst nmAssumpH) aExpr pExpr) catch _ => pure none
    let mut fields := [
      ("prop", Json.str name.toString),
      ("claim_kind", Json.str "attack"),
      ("assumption_semantic", aSem),
      ("param_semantic", pSem),
      ("c", Json.str (toString cNat))
    ]
    if let some h0 := h0Opt then
      fields := fields ++ [("H0", Json.str (toString h0))]
    return some (Json.mkObj fields)

  -- 3. Premise refutation: `¬ Assumption.HardAt a p k`
  if fn == mkConst ``Not && args.size == 1 then
    let inner ← unfoldUntil [nmHardAt] args[0]!
    if inner.getAppFn.consumeMData == mkConst nmHardAt && inner.getAppArgs.size == 3 then
      let aExpr ← canonAssumption inner.getAppArgs[0]!
      let pExpr ← canonParam inner.getAppArgs[1]!
      let kExpr := inner.getAppArgs[2]!
      let some kNat ← evalNatExpr kExpr | return none
      let aSem ← exprSemantic "assumption" [("assumption", aExpr)]
      let pSem ← exprSemantic "assumption-param" [("assumption", aExpr), ("param", pExpr)]
      return some (Json.mkObj [
        ("prop", Json.str name.toString),
        ("claim_kind", Json.str "refute_premise"),
        ("assumption_semantic", aSem),
        ("param_semantic", pSem),
        ("k", Json.str (toString kNat))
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
      let aCanon ← canonAssumption aExpr
      let aSem ← exprSemantic "assumption" [("assumption", aCanon)]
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
  let mut declPrims : Array Json := #[]
  let mut declAssumps : Array Json := #[]
  let mut modPrims : Array Expr := #[]
  let mut modRegs : Array Expr := #[]
  for ci in modConsts do
    if ci.name.isInternal then continue
    if ← isClosedPropDef ci.name then
      props := props.push ci.name
    if ci.levelParams.isEmpty then
      let ty := ci.type.consumeMData
      if ty == mkConst nmAssumption then
        let aCanon ← canonAssumption (mkConst ci.name [])
        declAssumps := declAssumps.push (← exprSemantic "assumption" [("assumption", aCanon)])
      else if ty == mkConst nmPrimitive then
        modPrims := modPrims.push (mkConst ci.name [])
      else if ty == mkConst nmRegistry then
        modRegs := modRegs.push (mkConst ci.name [])
      else if let .forallE _ dom body _ := ty then
        if body.consumeMData == .sort .zero && !body.hasLooseBVars then
          let d := dom.consumeMData
          if d.getAppFn.consumeMData == mkConst nmSubmission && d.getAppArgs.size == 2 then
            declPrims := declPrims.push (← exprSemantic "primitive-registry"
              [("primitive", d.getAppArgs[0]!), ("registry", d.getAppArgs[1]!)])
  -- If a primitive definition declares `(P, R)` directly without a `SubmissionProp` alias, record `(P, R)`.
  if declPrims.isEmpty then
    for p in modPrims do
      for r in modRegs do
        declPrims := declPrims.push (← exprSemantic "primitive-registry" [("primitive", p), ("registry", r)])

  props := props.qsort (·.toString < ·.toString)
  let propSet : NameSet := props.foldl (·.insert ·) {}
  let mut refd : NameSet := {}
  for ci in modConsts do
    if ci.name.isInternal then continue
    for u in ci.getUsedConstantsAsSet.toList do
      if u != ci.name && (propSet.contains u || (← isClosedPropDef u)) then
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
    ("declared_primitives", Json.arr declPrims),
    ("declared_assumptions", Json.arr declAssumps),
    ("claims", Json.arr claims)
  ]

end SigabaNeo.Platform.Inspect
