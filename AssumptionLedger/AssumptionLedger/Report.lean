import AssumptionLedger.Lattices
import SigabaNeo.Trusted.Check
import Lean

/-!
# JSON inspection, axiom auditing and submission eligibility check for `AssumptionLedger`

Provides elaboration-time commands consumed by `sigaba ledger` and compile-time tests:
* `#assumption_ledger_report`: audits every entry in `AssumptionLedger.allAssumptions` (verifying
  that its stored `definitionHash` matches the live canonical value hash of its `FrozenFamily`,
  that all cited heuristics belong to `approvedHeuristics`, that no IDs or definition hashes are
  duplicated, and that all proofs depend only on Lean's three standard axioms `propext`,
  `Classical.choice`, `Quot.sound`) and emits one JSON summary object;
* `#assumption_ledger_check_request`: consumes `/request.json` inside the read-only Bubblewrap
  sandbox without elaborating or running initializers from candidate modules, verifies ownership,
  source safety (`forbiddenCode` + zero `[init]` blocks), standard-only axioms and `Submission.Goal`
  binding on a `loadExts := false` environment first, and then evaluates `provedStrength`,
  `effectiveStrength` (`min` over all ledger entries) and `EligibleAt` (`SubmissionEligible`);
* `#assumption_ledger_check_submission <SubmissionTheorem>`: interactive compile-time check used by
  `AssumptionLedger.Tests`.
-/

namespace AssumptionLedger.Report

open Lean Meta Elab Command
open SigabaNeo SigabaNeo.AssumptionHash

def growthPartsToJson (cNum : Int) (cDen : Nat) (dNum : Int) (dDen : Nat)
    (eNum : Int) (eDen : Nat) : Json :=
  Json.mkObj [
    ("c_num", toJson cNum),
    ("c_den", toJson cDen),
    ("d_num", toJson dNum),
    ("d_den", toJson dDen),
    ("e_num", toJson eNum),
    ("e_den", toJson eDen)
  ]

/-- Metadata extracted from an `AttackEntry` for JSON reporting and append-only checks. -/
structure EntryMeta where
  id : String
  name : String
  citation : String
  heuristics : List String
  unconditional : Bool
  costHash : String

/-- Metadata extracted from a `LedgerAssumption` item in `allAssumptions`. -/
structure AssumptionMeta where
  expr : Expr
  decl : String
  id : String
  recordedHash : String
  computedHash : String
  hashMatches : Bool
  axioms : List String
  nonStandardAxioms : List String
  entries : List EntryMeta

private partial def formatExprRaw : Nat → Expr → String
  | 0, _ => "..."
  | _, .bvar i => s!"#{i}"
  | _, .fvar f => f.name.toString
  | _, .mvar m => m.name.toString
  | _, .sort u => s!"Sort({u})"
  | _, .const c _ => c.toString
  | _, .lit (.natVal n) => toString n
  | _, .lit (.strVal s) => s.quote
  | fuel + 1, .mdata _ x => formatExprRaw fuel x
  | fuel + 1, .proj s i x => s!"{formatExprRaw fuel x}.{s}.{i}"
  | fuel + 1, .lam n t b _ =>
    s!"(fun {n} : {formatExprRaw fuel t} => {formatExprRaw fuel b})"
  | fuel + 1, .forallE n t b _ =>
    s!"(forall {n} : {formatExprRaw fuel t}, {formatExprRaw fuel b})"
  | fuel + 1, .letE n _ v b _ =>
    s!"(let {n} := {formatExprRaw fuel v}; {formatExprRaw fuel b})"
  | fuel + 1, e@(.app _ _) =>
    let fn := formatExprRaw fuel e.getAppFn
    let args := e.getAppArgs.toList.map (formatExprRaw fuel)
    s!"({fn} {" ".intercalate args})"

/-- Extract the concrete items from a closed list expression via `whnf`. -/
partial def unpackListExpr (e : Expr) : MetaM (Array Expr) := do
  let v ← whnf e
  if v.isAppOfArity ``List.nil 1 then
    return #[]
  else if v.isAppOfArity ``List.cons 3 then
    let hd := v.getArg! 1
    let tl := v.getArg! 2
    return #[hd] ++ (← unpackListExpr tl)
  else
    throwError s!"expected concrete list expression, got {formatExprRaw 8 v}"

partial def evalNatAt? (e : Expr) : MetaM (Option Nat) := withTransparency .all do
  let w ← whnf e
  if let some n := w.rawNatLit? then return some n
  if w.isConstOf ``Nat.zero then return some 0
  if w.isAppOfArity ``Nat.succ 1 then
    return (← evalNatAt? (w.getArg! 0)).map (· + 1)
  return none

partial def evalNatAt (e : Expr) : MetaM Nat := do
  if let some n ← evalNatAt? e then return n
  let w ← withTransparency .all (whnf e)
  throwError s!"expected closed Nat, got {formatExprRaw 8 w}"

def evalIntAt? (e : Expr) : MetaM (Option Int) := withTransparency .all do
  let w ← whnf e
  if w.isAppOfArity ``Int.ofNat 1 then
    return (← evalNatAt? (w.getArg! 0)).map Int.ofNat
  if w.isAppOfArity ``Int.negSucc 1 then
    return (← evalNatAt? (w.getArg! 0)).map Int.negSucc
  return none

def evalIntAt (e : Expr) : MetaM Int := do
  if let some i ← evalIntAt? e then return i
  let w ← withTransparency .all (whnf e)
  throwError s!"expected closed Int, got {formatExprRaw 8 w}"

def evalBoolAt? (e : Expr) : MetaM (Option Bool) := do
  try
    withTheReader Core.Context ({ · with maxRecDepth := 2048 }) <| withTransparency .all do
      let w ← whnf e
      if w.isConstOf ``Bool.true then return some true
      if w.isConstOf ``Bool.false then return some false
      return none
  catch _ =>
    return none

def evalBoolAt (e : Expr) : MetaM Bool := do
  if let some b ← evalBoolAt? e then return b
  let w ← withTransparency .all (whnf e)
  throwError s!"expected closed Bool, got {formatExprRaw 8 w}"

def evalStringAt (e : Expr) : MetaM String := do
  let w ← whnf e
  if let .lit (.strVal s) := w then return s
  let items ← unpackListExpr (mkApp (mkConst ``String.toList) w)
  let mut cs : Array Char := #[]
  for item in items do
    let code ← evalNatAt (mkApp (mkConst ``Char.toNat) item)
    cs := cs.push (Char.ofNat code)
  return String.ofList cs.toList

def evalStringListAt (e : Expr) : MetaM (List String) := do
  let items ← unpackListExpr e
  let mut out : Array String := #[]
  for item in items do
    out := out.push (← evalStringAt item)
  return out.toList

def evalRatPartsAt? (qExpr : Expr) : MetaM (Option (Int × Nat)) := do
  try
    withTheReader Core.Context ({ · with maxRecDepth := 2048 }) do
      let some num ← evalIntAt? (mkApp (mkConst ``Rat.num) qExpr) | return none
      let some den ← evalNatAt? (mkApp (mkConst ``Rat.den) qExpr) | return none
      return some (num, den)
  catch _ =>
    return none

def evalRatPartsAt (qExpr : Expr) : MetaM (Int × Nat) := do
  let num ← evalIntAt (mkApp (mkConst ``Rat.num) qExpr)
  let den ← evalNatAt (mkApp (mkConst ``Rat.den) qExpr)
  return (num, den)

private def prettySymbolicCoeff (cExpr : Expr) : MetaM String := do
  let cShown ← try
    withTransparency .all <|
      withTheReader Core.Context ({ · with maxRecDepth := 1024 }) (whnf cExpr)
  catch _ =>
    pure cExpr
  let raw := formatExprRaw 10 cShown
  return if raw.length > 4096 then (raw.take 4096).toString ++ "..." else raw

def evalBoundJsonAt (gExpr : Expr) : MetaM Json := do
  let gWhnf ← withTransparency .all (whnf gExpr)
  let (dNum, dDen) ← evalRatPartsAt (mkApp (mkConst ``Size.d) gWhnf)
  let (eNum, eDen) ← evalRatPartsAt (mkApp (mkConst ``Size.e) gWhnf)
  let cExpr := mkApp (mkConst ``Size.c) gWhnf
  if let some (cNum, cDen) ← evalRatPartsAt? cExpr then
    return growthPartsToJson cNum cDen dNum dDen eNum eDen
  else
    let cText ← prettySymbolicCoeff cExpr
    return Json.mkObj [
      ("c_num", Json.null),
      ("c_den", Json.null),
      ("c_symbolic", toJson cText),
      ("d_num", toJson dNum),
      ("d_den", toJson dDen),
      ("e_num", toJson eNum),
      ("e_den", toJson eDen)
    ]

private def ratLt (a : Int × Nat) (b : Int × Nat) : Bool :=
  decide (a.1 * (b.2 : Int) < b.1 * (a.2 : Int))

private def ratEq (a : Int × Nat) (b : Int × Nat) : Bool :=
  decide (a.1 * (b.2 : Int) = b.1 * (a.2 : Int))

/-- Evaluate `provedStrength` or `effectiveStrength` into JSON by inspecting each entry's cost at
`θ` and selecting the lexicographic minimum `(d, e, c)`. When multiple entries tie at the minimal
`(d, e)` and at least one leading coefficient is symbolic (contains an `opaque` constant), all tied
minimal-order coefficients are combined under `min(...)`. -/
def evalStrengthJsonAt (entriesExpr : Expr) (thetaExpr : Expr)
    (unconditionalOnly : Bool) : MetaM Json := do
  let items ← unpackListExpr entriesExpr
  let mut bestOrder? : Option ((Int × Nat) × (Int × Nat)) := none
  let mut bestRat? : Option (Int × Nat) := none
  let mut symbolicExprs : Array Expr := #[]
  for item in items do
    let v ← whnf item
    unless v.isAppOfArity ``AttackEntry.mk 10 do continue
    if unconditionalOnly then
      let heurs ← evalStringListAt (v.getArg! 6)
      unless heurs.isEmpty do continue
    let costOpt ← withTransparency .all (whnf (mkApp (v.getArg! 8) thetaExpr))
    if costOpt.isAppOfArity ``Option.some 2 then
      let gExpr ← withTransparency .all (whnf (costOpt.getArg! 1))
      let dPair ← evalRatPartsAt (mkApp (mkConst ``Size.d) gExpr)
      let ePair ← evalRatPartsAt (mkApp (mkConst ``Size.e) gExpr)
      let cExpr := mkApp (mkConst ``Size.c) gExpr
      let cPair? ← evalRatPartsAt? cExpr
      match bestOrder? with
      | none =>
        bestOrder? := some (dPair, ePair)
        match cPair? with
        | some cp => bestRat? := some cp; symbolicExprs := #[]
        | none => bestRat? := none; symbolicExprs := #[cExpr]
      | some (bd, be) =>
        if ratLt dPair bd || (ratEq dPair bd && ratLt ePair be) then
          bestOrder? := some (dPair, ePair)
          match cPair? with
          | some cp => bestRat? := some cp; symbolicExprs := #[]
          | none => bestRat? := none; symbolicExprs := #[cExpr]
        else if ratEq dPair bd && ratEq ePair be then
          match cPair? with
          | some cp =>
            match bestRat? with
            | none => bestRat? := some cp
            | some bcp => if ratLt cp bcp then bestRat? := some cp
          | none =>
            symbolicExprs := symbolicExprs.push cExpr
  match bestOrder? with
  | none =>
    return Json.mkObj [("bounded", Json.bool false), ("growth", Json.null)]
  | some (bd, be) =>
    if symbolicExprs.isEmpty then
      let some (cNum, cDen) := bestRat?
        | throwError "internal error: missing rational leading coefficient"
      return Json.mkObj [
        ("bounded", Json.bool true),
        ("growth", growthPartsToJson cNum cDen bd.1 bd.2 be.1 be.2)
      ]
    else
      let mut terms : Array String := #[]
      if let some (cNum, cDen) := bestRat? then
        terms := terms.push (if cDen == 1 then s!"{cNum}" else s!"{cNum} / {cDen}")
      for sym in symbolicExprs do
        terms := terms.push (← prettySymbolicCoeff sym)
      let cText := match terms.toList with
        | [single] => single
        | many => s!"min({", ".intercalate many})"
      return Json.mkObj [
        ("bounded", Json.bool true),
        ("growth", Json.mkObj [
          ("c_num", Json.null),
          ("c_den", Json.null),
          ("c_symbolic", toJson cText),
          ("d_num", toJson bd.1),
          ("d_den", toJson bd.2),
          ("e_num", toJson be.1),
          ("e_den", toJson be.2)
        ])
      ]

def evalSubstJsonAt (sExpr : Expr) : MetaM Json := do
  let (aNum, aDen) ← evalRatPartsAt (mkApp (mkConst ``Subst.α) sExpr)
  let (kNum, kDen) ← evalRatPartsAt (mkApp (mkConst ``Subst.k) sExpr)
  let (mNum, mDen) ← evalRatPartsAt (mkApp (mkConst ``Subst.m) sExpr)
  return Json.mkObj [
    ("alpha_num", toJson aNum),
    ("alpha_den", toJson aDen),
    ("k_num", toJson kNum),
    ("k_den", toJson kDen),
    ("m_num", toJson mNum),
    ("m_den", toJson mDen)
  ]

private def collectExprAxioms (e : Expr) : MetaM (Array Name) := do
  let mut seen : NameSet := {}
  for c in e.getUsedConstants do
    for ax in ← collectAxioms c do
      seen := seen.insert ax
  return seen.toArray.qsort (fun a b => a.toString < b.toString)

def inspectLedgerAssumptionExpr (aExpr : Expr) : MetaM AssumptionMeta := do
  let declLabel := (aExpr.getAppFn.constName?.map toString).getD "<inline>"
  let idVal ← evalStringAt (mkApp2 (mkConst ``LedgerAssumption.id)
    (mkConst ``approvedHeuristics) aExpr)
  let recHash ← evalStringAt (mkApp2 (mkConst ``LedgerAssumption.definitionHash)
    (mkConst ``approvedHeuristics) aExpr)
  let famExpr := mkApp2 (mkConst ``LedgerAssumption.family) (mkConst ``approvedHeuristics) aExpr
  let shapeExpr := mkApp (mkConst ``Lattices.Regimes.FrozenFamily.Shape) famExpr
  let probExpr := mkApp (mkConst ``Lattices.Regimes.FrozenFamily.problem) famExpr
  let compHash ← hashShapeAndProblem shapeExpr probExpr
  let axSorted := (← collectExprAxioms aExpr).toList
  let badAx : List Name := axSorted.filter (fun a => !SigabaNeo.Check.standardAxioms.contains a)
  let entriesExpr := mkApp2 (mkConst ``LedgerAssumption.entries)
    (mkConst ``approvedHeuristics) aExpr
  let itemExprs ← unpackListExpr entriesExpr
  let mut metas : Array EntryMeta := #[]
  for item in itemExprs do
    let v ← whnf item
    if v.isAppOfArity ``AttackEntry.mk 10 then
      let eid ← evalStringAt (v.getArg! 3)
      let ename ← evalStringAt (v.getArg! 4)
      let ecit ← evalStringAt (v.getArg! 5)
      let eheur ← evalStringListAt (v.getArg! 6)
      let ecostHash ← hashExpr (v.getArg! 8) (ledgerV1 := true)
      metas := metas.push {
        id := eid
        name := ename
        citation := ecit
        heuristics := eheur
        unconditional := eheur.isEmpty
        costHash := ecostHash
      }
    else
      throwError "unexpected AttackEntry constructor shape in {declLabel}"
  return {
    expr := aExpr
    decl := declLabel
    id := idVal
    recordedHash := recHash
    computedHash := compHash
    hashMatches := recHash == compHash
    axioms := axSorted.map toString
    nonStandardAxioms := badAx.map toString
    entries := metas.toList
  }

def buildLedgerReport : MetaM Json := do
  let mut allOk := true
  let mut errors : Array String := #[]
  for rootConst in [``approvedHeuristics, ``allAssumptions] do
    let badRoot := (← collectAxioms rootConst).filter
      (fun a => !SigabaNeo.Check.standardAxioms.contains a)
    unless badRoot.isEmpty do
      allOk := false
      errors := errors.push s!"{rootConst}: depends on non-standard axioms {badRoot.toList}"
  let heurExprs ← unpackListExpr (mkConst ``approvedHeuristics)
  let mut heursJson : Array Json := #[]
  let mut seenHeurIds : Std.HashSet String := {}
  let mut approvedIds : List String := []
  for hExpr in heurExprs do
    let hDecl := (hExpr.getAppFn.constName?.map toString).getD "<inline>"
    let hid ← evalStringAt (mkApp (mkConst ``HeuristicSpec.id) hExpr)
    let htitle ← evalStringAt (mkApp (mkConst ``HeuristicSpec.title) hExpr)
    let hcit ← evalStringAt (mkApp (mkConst ``HeuristicSpec.citation) hExpr)
    let stmtTy ← ppExpr (← whnf (mkApp (mkConst ``HeuristicSpec.statement) hExpr))
    let hHash ← hashExpr hExpr (ledgerV1 := true)
    if seenHeurIds.contains hid then
      allOk := false
      errors := errors.push s!"duplicate heuristic id `{hid}` in approvedHeuristics"
    seenHeurIds := seenHeurIds.insert hid
    approvedIds := approvedIds ++ [hid]
    heursJson := heursJson.push <| Json.mkObj [
      ("id", toJson hid),
      ("declaration", toJson hDecl),
      ("title", toJson htitle),
      ("citation", toJson hcit),
      ("hash", toJson hHash),
      ("statement", toJson (toString stmtTy))
    ]
  let assumpExprs ← unpackListExpr (mkConst ``allAssumptions)
  let mut asJson : Array Json := #[]
  let mut seenAssumpIds : Std.HashSet String := {}
  let mut seenDefHashes : Std.HashSet String := {}
  for aExpr in assumpExprs do
    let m ← inspectLedgerAssumptionExpr aExpr
    if seenAssumpIds.contains m.id then
      allOk := false
      errors := errors.push s!"duplicate assumption id `{m.id}` in allAssumptions"
    seenAssumpIds := seenAssumpIds.insert m.id
    if seenDefHashes.contains m.computedHash then
      allOk := false
      errors := errors.push s!"duplicate definitionHash `{m.computedHash}` in allAssumptions"
    seenDefHashes := seenDefHashes.insert m.computedHash
    unless m.hashMatches do
      allOk := false
      errors := errors.push
        s!"{m.id}: recorded hash {m.recordedHash} != live hash {m.computedHash}"
    unless m.nonStandardAxioms.isEmpty do
      allOk := false
      errors := errors.push
        s!"{m.id}: depends on non-standard axioms {m.nonStandardAxioms}"
    let mut seenEntryIds : Std.HashSet String := {}
    for e in m.entries do
      if seenEntryIds.contains e.id then
        allOk := false
        errors := errors.push s!"{m.id}: duplicate attack entry id `{e.id}`"
      seenEntryIds := seenEntryIds.insert e.id
      for hid in e.heuristics do
        unless approvedIds.contains hid do
          allOk := false
          errors := errors.push s!"{m.id}/{e.id}: unapproved heuristic {hid}"
    let entriesArr := m.entries.toArray.map fun e => Json.mkObj [
      ("id", toJson e.id),
      ("name", toJson e.name),
      ("citation", toJson e.citation),
      ("heuristics", toJson e.heuristics),
      ("unconditional", toJson e.unconditional),
      ("costHash", toJson e.costHash)
    ]
    asJson := asJson.push <| Json.mkObj [
      ("id", toJson m.id),
      ("declaration", toJson m.decl),
      ("definitionHash", toJson m.recordedHash),
      ("computedHash", toJson m.computedHash),
      ("hashMatches", toJson m.hashMatches),
      ("axioms", toJson m.axioms),
      ("entries", Json.arr entriesArr)
    ]
  return Json.mkObj [
    ("schema", "sigaba-assumption-ledger/1"),
    ("ok", Json.bool allOk),
    ("errors", toJson errors),
    ("heuristics", Json.arr heursJson),
    ("assumptions", Json.arr asJson)
  ]

private def emitJsonResult (j : Json) : CommandElabM Unit := do
  let line := j.compress
  if ← System.FilePath.pathExists "/out" then
    IO.FS.writeFile "/out/result.json" (line ++ "\n")
  else
    logInfo m!"{line}"

/-- Audit `AssumptionLedger` and emit the JSON report (`/out/result.json` in sandbox, or info log). -/
elab "#assumption_ledger_report" : command => do
  let j ← liftTermElabM <| withTheReader Core.Context ({ · with maxHeartbeats := 0 })
    buildLedgerReport
  emitJsonResult j

/-- Unwrap outer `Subtype` layers on a problem's regime shape (`where pred` or `(regime := r₀)`),
returning `(baseShape, projectToBase, isRestricted)`. -/
private partial def unwrapRegimeSubtype (fuel : Nat) (shapeExpr : Expr) :
    MetaM (Expr × (Expr → Expr) × Bool) := do
  if fuel == 0 then return (shapeExpr, id, false)
  let w ← whnf shapeExpr
  if w.isAppOfArity ``Subtype 2 then
    let uLevels := w.getAppFn.constLevels!
    let alpha := w.getArg! 0
    let pred := w.getArg! 1
    let proj1 (x : Expr) : Expr := mkApp3 (mkConst ``Subtype.val uLevels) alpha pred x
    let (base, projRest, _) ← unwrapRegimeSubtype (fuel - 1) alpha
    return (base, fun x => projRest (proj1 x), true)
  else
    return (shapeExpr, id, false)

/-- Evaluate a submission's premises against `AssumptionLedger` by matching canonical assumption
definition hashes (plus definitional equality of `(Shape, problem)`, unwrapping `Subtype`-restricted
regime shapes) and evaluating `provedStrength`, `effectiveStrength` and `EligibleAt`. -/
def checkSubmissionAgainstLedger (subName : Name) (requestId? : Option String := none)
    (moduleName? : Option Name := none) (problemOwner? : Option Name := none) : MetaM Json := do
  let env ← getEnv
  let dataName := subName ++ `data
  let some (.defnInfo dataInfo) := env.find? dataName
    | throwError "missing submission data `{dataName}`"
  let ty ← whnf dataInfo.type
  unless ty.isAppOfArity ``SigabaNeo.Submission 2 do
    throwError "`{dataName}` is not a `SigabaNeo.Submission`"
  let primExpr := ty.appFn!.appArg!
  let some probName := primExpr.getAppFn.constName?
    | throwError s!"cannot identify problem constant from `{formatExprRaw 8 primExpr}`"
  let probOwnerStr := match problemOwner? <|> SigabaNeo.Check.moduleOf? env probName with
    | some m => m.toString
    | none => ""
  let asConst := probName ++ `assumptions
  let probAssumpExprs ← problemAssumptionExprs asConst
  let assumpExprs ← unpackListExpr (mkConst ``allAssumptions)
  let mut ledgerByHash : Std.HashMap String AssumptionMeta := {}
  let mut ledgerList : Array AssumptionMeta := #[]
  let mut errors : Array String := #[]
  for aExpr in assumpExprs do
    let m ← inspectLedgerAssumptionExpr aExpr
    unless m.hashMatches do
      errors := errors.push s!"ledger integrity failure on {m.id}: hash mismatch"
    unless m.nonStandardAxioms.isEmpty do
      errors := errors.push s!"ledger integrity failure on {m.id}: non-standard axioms"
    if ledgerByHash.contains m.computedHash then
      errors := errors.push s!"ledger integrity failure: duplicate definitionHash {m.computedHash}"
    ledgerByHash := ledgerByHash.insert m.computedHash m
    ledgerList := ledgerList.push m
  let mut matchedFamilies : Array Json := #[]
  let mut declForIdx : Array (Option (AssumptionMeta × Expr × (Expr → Expr))) := #[]
  for idx in [:probAssumpExprs.size] do
    let probAssumpExpr := probAssumpExprs[idx]!
    let probShape := mkApp (mkConst ``SigabaNeo.Assumption.Shape) probAssumpExpr
    let probProb := mkApp (mkConst ``SigabaNeo.Assumption.problem) probAssumpExpr
    let (baseShape, projectTheta, isRestricted) ← unwrapRegimeSubtype 4 probShape
    if !isRestricted then
      let h ← hashAssumptionExpr probAssumpExpr
      match ledgerByHash[h]? with
      | some m =>
        let famExpr := mkApp2 (mkConst ``LedgerAssumption.family)
          (mkConst ``approvedHeuristics) m.expr
        let ledgerShape := mkApp (mkConst ``Lattices.Regimes.FrozenFamily.Shape) famExpr
        let ledgerProb := mkApp (mkConst ``Lattices.Regimes.FrozenFamily.problem) famExpr
        if ← (isDefEq probShape ledgerShape) <&&> (isDefEq probProb ledgerProb) then
          declForIdx := declForIdx.push (some (m, probShape, projectTheta))
          matchedFamilies := matchedFamilies.push <| Json.mkObj [
            ("index", toJson idx),
            ("definitionHash", toJson h),
            ("matched", Json.bool true),
            ("ledgerId", toJson m.id)
          ]
        else
          declForIdx := declForIdx.push none
          errors := errors.push
            s!"problem assumption #{idx} (hash {h}) is not definitionally equal to {m.id}"
          matchedFamilies := matchedFamilies.push <| Json.mkObj [
            ("index", toJson idx),
            ("definitionHash", toJson h),
            ("matched", Json.bool false),
            ("ledgerId", Json.null)
          ]
      | none =>
        declForIdx := declForIdx.push none
        errors := errors.push
          s!"problem assumption #{idx} (hash {h}) is not registered in AssumptionLedger"
        matchedFamilies := matchedFamilies.push <| Json.mkObj [
          ("index", toJson idx),
          ("definitionHash", toJson h),
          ("matched", Json.bool false),
          ("ledgerId", Json.null)
        ]
    else
      let probShapeDom ← whnf probShape
      let mut candidates : Array AssumptionMeta := #[]
      for m in ledgerList do
        let famExpr := mkApp2 (mkConst ``LedgerAssumption.family)
          (mkConst ``approvedHeuristics) m.expr
        let ledgerShape := mkApp (mkConst ``Lattices.Regimes.FrozenFamily.Shape) famExpr
        let ledgerProb := mkApp (mkConst ``Lattices.Regimes.FrozenFamily.problem) famExpr
        if ← isDefEq baseShape ledgerShape then
          let liftedProb := Expr.lam `r probShapeDom
            (mkApp ledgerProb (projectTheta (.bvar 0))) .default
          if ← isDefEq probProb liftedProb then
            candidates := candidates.push m
      if let #[m] := candidates then
        declForIdx := declForIdx.push (some (m, probShape, projectTheta))
        matchedFamilies := matchedFamilies.push <| Json.mkObj [
          ("index", toJson idx),
          ("definitionHash", toJson m.computedHash),
          ("restricted", Json.bool true),
          ("matched", Json.bool true),
          ("ledgerId", toJson m.id)
        ]
      else
        let rawH ← hashAssumptionExpr probAssumpExpr
        declForIdx := declForIdx.push none
        errors := errors.push
          s!"problem assumption #{idx} (restricted regime, hash {rawH}) does not uniquely match AssumptionLedger"
        matchedFamilies := matchedFamilies.push <| Json.mkObj [
          ("index", toJson idx),
          ("definitionHash", toJson rawH),
          ("restricted", Json.bool true),
          ("matched", Json.bool false),
          ("ledgerId", Json.null)
        ]
  -- Enumerate all requirement constructors of `P.PropIndex` and evaluate every premise.
  let propIdxTy ← whnf (mkApp (mkConst ``Primitive.PropIndex) primExpr)
  let some propIdxName := propIdxTy.getAppFn.constName?
    | throwError s!"cannot determine PropIndex enumeration `{formatExprRaw 8 propIdxTy}`"
  let .inductInfo propInd ← getConstInfo propIdxName
    | throwError s!"`{propIdxName}` is not an inductive requirement enumeration"
  let depsFn := mkApp3 (mkConst ``Submission.deps) primExpr (ty.appArg!) (mkConst dataName)
  let mut premiseReports : Array Json := #[]
  let mut allEligible := errors.isEmpty
  for ctor in propInd.ctors do
    let reqLabel := (ctor.replacePrefix propIdxName .anonymous).toString
    let depListExpr := mkApp depsFn (mkConst ctor)
    let items ← unpackListExpr depListExpr
    for dExpr in items do
      let dv ← whnf dExpr
      unless dv.isAppOfArity ``Premise.mk 5 do
        throwError s!"unexpected premise term `{formatExprRaw 8 dv}`"
      let nExpr := dv.getArg! 1
      let rawThetaExpr := dv.getArg! 2
      let sigmaExpr := dv.getArg! 3
      let targetExpr := dv.getArg! 4
      let idxVal ← evalNatAt (mkProj ``Fin 0 nExpr)
      let sigmaJson ← evalSubstJsonAt sigmaExpr
      let targetJson ← evalBoundJsonAt targetExpr
      match declForIdx[idxVal]?.join with
      | none =>
        allEligible := false
        premiseReports := premiseReports.push <| Json.mkObj [
          ("requirement", toJson reqLabel),
          ("assumptionIndex", toJson idxVal),
          ("ledgerId", Json.null),
          ("eligible", Json.bool false),
          ("reason", "unregistered assumption definition hash"),
          ("subst", sigmaJson),
          ("requested", targetJson)
        ]
      | some (m, expectedProbShape, projectTheta) =>
        let famExpr := mkApp2 (mkConst ``LedgerAssumption.family)
          (mkConst ``approvedHeuristics) m.expr
        let ledgerShape := mkApp (mkConst ``Lattices.Regimes.FrozenFamily.Shape) famExpr
        let entriesExpr := mkApp2 (mkConst ``LedgerAssumption.entries)
          (mkConst ``approvedHeuristics) m.expr
        unless ← isDefEq (← inferType rawThetaExpr) expectedProbShape do
          allEligible := false
          errors := errors.push s!"shape type mismatch on {m.id} in requirement {reqLabel}"
          continue
        let thetaExpr := projectTheta rawThetaExpr
        unless ← isDefEq (← inferType thetaExpr) ledgerShape do
          allEligible := false
          errors := errors.push s!"projected regime type mismatch on {m.id} in requirement {reqLabel}"
          continue
        let provedJson ← evalStrengthJsonAt entriesExpr thetaExpr true
        let effJson ← evalStrengthJsonAt entriesExpr thetaExpr false
        -- Evaluate `LedgerAssumption.effectiveCoversB` (provably equivalent to `EligibleAt` by
        -- `eligibleAt_effective_iff_bool`), avoiding `min` across symbolic/opaque leading constants.
        let eligBoolExpr := mkAppN (mkConst ``LedgerAssumption.effectiveCoversB)
          #[mkConst ``approvedHeuristics, m.expr, thetaExpr, sigmaExpr, targetExpr]
        let isElig ← match ← evalBoolAt? eligBoolExpr with
          | some b => pure b
          | none =>
            errors := errors.push
              s!"cannot decide eligibility on {m.id} in requirement {reqLabel} (symbolic regime constant)"
            pure false
        unless isElig do allEligible := false
        premiseReports := premiseReports.push <| Json.mkObj [
          ("requirement", toJson reqLabel),
          ("assumptionIndex", toJson idxVal),
          ("ledgerId", toJson m.id),
          ("definitionHash", toJson m.computedHash),
          ("provedStrength", provedJson),
          ("effectiveStrength", effJson),
          ("subst", sigmaJson),
          ("requested", targetJson),
          ("eligible", Json.bool isElig)
        ]
  let mut fields : List (String × Json) := [
    ("schema", "sigaba-ledger-eligibility/1"),
    ("submission", toJson subName.toString),
    ("problem", toJson probName.toString),
    ("problemModule", toJson probOwnerStr),
    ("eligible", Json.bool allEligible),
    ("errors", toJson errors),
    ("assumptions", Json.arr matchedFamilies),
    ("premises", Json.arr premiseReports)
  ]
  if let some modName := moduleName? then
    fields := ("module", toJson modName.toString) :: fields
  if let some reqId := requestId? then
    fields := ("requestId", toJson reqId) :: fields
  return Json.mkObj fields

/-! ### Isolated `/request.json` sandbox runner (zero candidate command/initializer execution) -/

private def compilerAuxIn (env : Environment) (mod : Name) : Name → Bool
  | n@(.str f "_unsafe_rec") => match env.find? n, env.find? f with
    | some (.defnInfo d), some (.defnInfo g) =>
      d.safety == .partial && g.safety == .safe && SigabaNeo.Check.moduleOf? env f == some mod
    | _, _ => false
  | n@(.str (.str t "ctorIdx") "_impl") => match env.find? n with
    | some (.defnInfo d) => d.safety == .unsafe && dataType t
    | _ => false
  | n@(.str t "ctorIdx") => match env.find? n with
    | some (.defnInfo d) => d.safety == .safe && dataType t &&
      Compiler.getImplementedBy? env n == some (n ++ `_impl)
    | _ => false
  | _ => false
where
  dataType (t : Name) : Bool := match env.find? t with
    | some (.inductInfo i) => SigabaNeo.Check.moduleOf? env t == some mod && resultSort i.type
    | _ => false
  resultSort : Expr → Bool
    | .forallE _ _ b _ => resultSort b
    | .sort l => l.isNeverZero
    | _ => false

private def forbiddenCodeAndInit (env : Environment) (modules : NameSet) : Array String := Id.run do
  let mut issues := #[]
  for mod in modules do
    let some i := env.getModuleIdx? mod | continue
    let mdata := env.header.moduleData[i.toNat]!
    for (extName, entries) in mdata.entries do
      if (extName == `init || extName == `builtin_init ||
          extName == regularInitAttr.attr.name || extName == builtinInitAttr.attr.name) &&
          !entries.isEmpty then
        issues := issues.push s!"{mod} declares a module initializer"
    for ci in mdata.constants do
      if isIOUnitRegularInitFn env ci.name || isIOUnitBuiltinInitFn env ci.name ||
          (getInitFnNameForCore? env regularInitAttr ci.name).isSome ||
          (getInitFnNameForCore? env builtinInitAttr ci.name).isSome then
        issues := issues.push s!"{ci.name} declares an initializer"
        continue
      if compilerAuxIn env mod ci.name then continue
      let why := if ci.isUnsafe then "unsafe" else if ci.isPartial then "partial"
        else if (Compiler.getImplementedBy? env ci.name).isSome then "implemented_by"
        else if isExtern env ci.name then "extern" else ""
      if !why.isEmpty then issues := issues.push s!"{ci.name} is {why}"
  return issues

private def bindSubmissionInEnv (env : Environment) (owner u : Name) :
    Except String (Name × Name) := do
  unless SigabaNeo.Check.moduleOf? env `SigabaNeo.Submission.Goal ==
        some `SigabaNeo.Trusted.Submission &&
      SigabaNeo.Check.moduleOf? env `SigabaNeo.Submission ==
        some `SigabaNeo.Trusted.Submission &&
      SigabaNeo.Check.moduleOf? env `SigabaNeo.Registry.of ==
        some `SigabaNeo.Trusted.Assumption do
    throw "missing trusted submission vocabulary"
  let some (.thmInfo proof) := env.find? u | throw s!"there is no theorem {u}"
  for n in [u, u ++ `data, u ++ `target] do
    unless SigabaNeo.Check.moduleOf? env n == some owner do
      throw s!"{n} is not declared by {owner}"
  let bad := s!"expected a closed submission {u} for {u}.data"
  let some (.defnInfo target) := env.find? (u ++ `target) | throw bad
  let some (.defnInfo data) := env.find? (u ++ `data) | throw bad
  let ty := data.type.consumeMData
  unless proof.levelParams.isEmpty && proof.type == mkConst (u ++ `target) &&
      target.levelParams.isEmpty && data.levelParams.isEmpty &&
      target.safety == .safe && data.safety == .safe &&
      ty.isAppOfArity `SigabaNeo.Submission 2 &&
      SigabaNeo.Check.isSubmissionCtor data.value do
    throw bad
  let primitive := ty.appFn!.appArg!.consumeMData
  let some p := primitive.getAppFn.constName? | throw bad
  let some problemOwner := SigabaNeo.Check.moduleOf? env p | throw bad
  for n in [p, p ++ `assumptions, p ++ `registry] do
    unless SigabaNeo.Check.moduleOf? env n == some problemOwner do
      throw s!"problem declaration {n} is not owned by {problemOwner}"
    let some (.defnInfo d) := env.find? n | throw s!"expected problem definition {n}"
    unless d.levelParams.isEmpty && d.safety == .safe do
      throw s!"expected a closed problem definition {n}"
  let some (.defnInfo prim) := env.find? p | throw s!"missing problem {p}"
  let some (.defnInfo families) := env.find? (p ++ `assumptions)
    | throw s!"missing assumptions of {p}"
  let some (.defnInfo registry) := env.find? (p ++ `registry)
    | throw s!"missing registry of {p}"
  let .forallE _ index family _ := families.type.consumeMData
    | throw s!"invalid assumption family of {p}"
  unless prim.type.getForallBody.isConstOf `SigabaNeo.Primitive &&
      family.isConstOf `SigabaNeo.Assumption &&
      registry.value.consumeMData ==
        mkApp2 (mkConst `SigabaNeo.Registry.of) index (mkConst (p ++ `assumptions)) do
    throw s!"invalid primitive or registry of {p}"
  let goal := mkApp4 (mkConst `SigabaNeo.Submission.Goal) index primitive
    (mkConst (p ++ `assumptions)) (mkConst (u ++ `data))
  unless ty.appArg!.consumeMData == mkConst (p ++ `registry) &&
      target.value.consumeMData == goal do
    throw bad
  return (p, problemOwner)

private def runMetaInEnv (env : Environment) (x : MetaM α) : IO α := do
  let coreCtx : Core.Context := {
    fileName := "<assumption-ledger>"
    fileMap := default
    maxHeartbeats := 0
  }
  let ((res, _), _) ← (x.run {} {}).toIO coreCtx { env }
  return res

/-- Replay only the transitive local constant closure of the submission's data/target and the
problem's assumptions/registry (closing inductive blocks `all` / `ctors` / `rec`). This kernel-checks
every schedule, `fits` proof, circuit, problem and premise in seconds without re-replaying a 50k-line
submission proof that `sigaba verify` already replays in `SigabaNeo.Trusted.Check`. -/
private def replayDataClosure (env : Environment) (localMods : Array Name)
    (roots : List Name) : IO Environment := do
  let localSet : NameSet := .ofList localMods.toList
  let baseImports := env.header.moduleNames.filter (!localSet.contains ·)
  let base ← importModules (baseImports.map ({module := ·})) {} (loadExts := false)
  for m in base.header.moduleNames do
    if localSet.contains m then
      throw <| IO.userError s!"replay base already contains {m}"
  let mut new : Std.HashMap Name ConstantInfo := {}
  let mut todo : List Name := roots
  while let c :: rest := todo do
    todo := rest
    if new.contains c then continue
    let some owner := SigabaNeo.Check.moduleOf? env c | continue
    unless localSet.contains owner do continue
    let some ci := env.find? c | continue
    new := new.insert c ci
    for dep in ci.getUsedConstantsAsSet do
      if !new.contains dep then todo := dep :: todo
    match ci with
    | .inductInfo iv =>
      for ind in iv.all do
        if !new.contains ind then todo := ind :: todo
        if let some (.inductInfo indInfo) := env.find? ind then
          for ctor in indInfo.ctors do
            if !new.contains ctor then todo := ctor :: todo
          let recName := mkRecName ind
          if !new.contains recName then todo := recName :: todo
    | .ctorInfo cv =>
      if !new.contains cv.induct then todo := cv.induct :: todo
    | .recInfo rv =>
      for ind in rv.all do
        if !new.contains ind then todo := ind :: todo
    | _ => pure ()
  return .ofKernelEnv (← base.toKernelEnv.replay new)

private unsafe def handleSubmissionRequest (request : Json) : IO Json := do
  let field (k : String) := IO.ofExcept (request.getObjValAs? String k)
  let reqId ← field "requestId"
  let modStr ← field "module"
  let thmStr ← field "theorem"
  let modName := modStr.toName
  let subName := thmStr.toName
  let failClosed (probStr probModStr : String) (errs : Array String) : Json :=
    Json.mkObj [
      ("requestId", toJson reqId),
      ("module", toJson modStr),
      ("schema", "sigaba-ledger-eligibility/1"),
      ("submission", toJson thmStr),
      ("problem", toJson probStr),
      ("problemModule", toJson probModStr),
      ("eligible", Json.bool false),
      ("errors", toJson errs),
      ("assumptions", Json.arr #[]),
      ("premises", Json.arr #[])
    ]
  let expectLocal := (request.getObjValAs? Bool "expectLocal").toOption.getD false
  let hasLocalList := (request.getObjValAs? Bool "hasLocalList").toOption.getD false
  let expectedLocals :=
    ((request.getObjValAs? (Array String) "localModules").toOption.getD #[]).map String.toName
  -- Step 1: Load environment with `loadExts := false` (before `enableInitializersExecution`) so NO
  -- candidate extension or initializer can execute before source safety, initializer absence,
  -- module origin/closure matching, theorem ownership, kernel replay and axioms are verified.
  let rawEnv ← importModules
    #[{module := `AssumptionLedger.Lattices}, {module := modName}] {} (loadExts := false)
  let targetPath := (← findOLean modName).toString
  if expectLocal && !targetPath.startsWith "/modules/" then
    return failClosed "" "" #[s!"target module {modName} did not resolve to /modules/"]
  let mut checkSet : NameSet := {modName}
  let mut localMods : Array Name := #[]
  for m in rawEnv.header.moduleNames do
    let path := (← findOLean m).toString
    if path.startsWith "/modules/" then
      if m == `AssumptionLedger || m.getRoot == `AssumptionLedger then
        return failClosed "" "" #[s!"local module {m} shadows AssumptionLedger"]
      checkSet := checkSet.insert m
      localMods := localMods.push m
  if hasLocalList then
    unless localMods.size == expectedLocals.size && expectedLocals.all localMods.contains &&
        localMods.contains modName do
      return failClosed "" "" #["imported local modules differ from the selected source closure"]
  let codeIssues := forbiddenCodeAndInit rawEnv checkSet
  unless codeIssues.isEmpty do
    return failClosed "" "" (codeIssues.take 10)
  let (probName, probOwner) ← match bindSubmissionInEnv rawEnv modName subName with
    | .ok pair => pure pair
    | .error err => return failClosed "" "" #[err]
  let skipReplay := (request.getObjValAs? Bool "skipReplay").toOption.getD false
  let dataRoots := [subName ++ `data, subName ++ `target,
    probName, probName ++ `assumptions, probName ++ `registry]
  let checkedDataEnv ← if localMods.isEmpty || skipReplay then pure rawEnv else
    try replayDataClosure rawEnv localMods dataRoots
    catch e => return failClosed probName.toString probOwner.toString #[s!"kernel replay failed: {e}"]
  for root in dataRoots do
    for ax in ← SigabaNeo.Check.proofAxioms checkedDataEnv root do
      unless SigabaNeo.Check.standardAxioms.contains ax do
        return failClosed probName.toString probOwner.toString
          #[s!"{root} depends on the axiom {ax}"]
  for ax in ← SigabaNeo.Check.proofAxioms rawEnv subName do
    unless SigabaNeo.Check.standardAxioms.contains ax do
      return failClosed probName.toString probOwner.toString
        #[s!"{subName} depends on the axiom {ax}"]
  -- Step 2: Load `MetaM` projection/reducibility extensions. `/modules` contains `.olean` files
  -- only (no `.component` bytecode), zero `[init]` blocks exist in `checkSet`, and `checkSubmissionAgainstLedger`
  -- formats all terms structurally (`formatExprRaw`, never `ppExpr` or `DelabM`).
  try
    enableInitializersExecution
    let metaEnv ← importModules
      #[{module := `AssumptionLedger.Lattices}, {module := modName}] {} (loadExts := true)
    runMetaInEnv metaEnv
      (checkSubmissionAgainstLedger subName (some reqId) (some modName) (some probOwner))
  catch e =>
    return failClosed probName.toString probOwner.toString #[toString e]

/-- Consume `/request.json` inside the fresh Bubblewrap sandbox and write `/out/result.json`. -/
elab "#assumption_ledger_check_request" : command => do
  let request ← liftIO <| IO.ofExcept (Json.parse (← IO.FS.readFile "/request.json"))
  let result ← liftIO <| unsafe handleSubmissionRequest request
  liftIO <| IO.FS.writeFile "/out/result.json" (result.compress ++ "\n")

/-- Check a submission theorem's premises against `AssumptionLedger` at compile time. -/
elab "#assumption_ledger_check_submission " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let j ← liftTermElabM <| withTheReader Core.Context ({ · with maxHeartbeats := 0 })
    (checkSubmissionAgainstLedger c)
  emitJsonResult j

end AssumptionLedger.Report
