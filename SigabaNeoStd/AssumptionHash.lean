import SigabaNeo.Trusted.Assumption
import SigabaNeoDSL.Vocab.Spec
import Lean

/-!
# Canonical value hashes of assumption definitions

Assumption definitions live in `SigabaNeoStd` (or a problem's approved closure) and are frozen once
reviewed, while their current strengths live in the external `AssumptionLedger` package. To connect
a premise in a project (which may pin an older revision of `SigabaNeo` and never imports
`AssumptionLedger`) to the latest `AssumptionLedger`, each assumption family `(Shape, problem)` is
identified by a canonical value hash rather than by its declaration name.

Following `SigabaNeo.Circuit.Report`:
* constants from Lean, Mathlib, Cslib and `SigabaNeo.Trusted` stand for themselves;
* every other constant is hashed by its normalized definition body (for `Prop`-valued constants and
  theorems, by their normalized proposition type, respecting proof irrelevance; for inductive types
  and structures, by their parameter count, type signature and constructor types);
* binder names, declaration names, `let`-bindings, beta-redexes and eta-expansions are normalized
  away, and `Assumption` / `FrozenFamily` strength fields are excluded so that changing or omitting
  a strength never changes the assumption's definition hash.
-/

namespace SigabaNeo.AssumptionHash

open Lean Meta

/-! ### FNV-1a 64-bit digest -/

def fnv1a (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def hex (h : UInt64) : String :=
  let s := (Nat.toDigits 16 h.toNat) |> String.ofList
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def digestString (s : String) : String :=
  hex (fnv1a s)

/-! ### Normalization and canonical expression hashing -/

/-- Roots of the external libraries whose constants stand for themselves by name. -/
def externalRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Cslib, `Aesop, `Qq, `Plausible,
    `ProofWidgets, `ImportGraph, `LeanSearchClient]

/-- Whether a constant belongs to Lean, upstream libraries or the trusted core. -/
def isExternal (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    externalRoots.contains m.getRoot || (`SigabaNeo.Trusted).isPrefixOf m ||
      m == `SigabaNeo

/-- Pure open-term normalization: strips metadata, substitutes `let`-bindings, beta-reduces lambda
applications and eta-contracts `fun x => f x`. -/
partial def normalizeOpen (e : Expr) : Expr :=
  match e with
  | .mdata _ x => normalizeOpen x
  | .letE _ _ v b _ => normalizeOpen (b.instantiate1 v)
  | .app _ _ =>
    if e.getAppFn.isLambda then
      normalizeOpen e.headBeta
    else
      let f' := normalizeOpen e.appFn!
      let a' := normalizeOpen e.appArg!
      if f'.isLambda then
        normalizeOpen ((Expr.app f' a').headBeta)
      else
        .app f' a'
  | .lam n t b bi =>
    let b' := normalizeOpen b
    match b' with
    | .app g (.bvar 0) =>
      if !g.hasLooseBVar 0 then g.lowerLooseBVars 1 1
      else .lam n (normalizeOpen t) b' bi
    | _ => .lam n (normalizeOpen t) b' bi
  | .forallE n t b bi => .forallE n (normalizeOpen t) (normalizeOpen b) bi
  | .proj s i x => .proj s i (normalizeOpen x)
  | _ => e

structure HashState where
  hashes : Std.HashMap Name String := {}

abbrev HashM := StateRefT HashState MetaM

mutual
/-- Canonical string form of a normalized expression. -/
partial def canon (e0 : Expr) : HashM String := do
  let e := normalizeOpen e0
  match e with
  | .bvar i => return s!"#{i}"
  | .fvar _ | .mvar _ => return "?"
  | .sort u => return s!"S({u})"
  | .const c us =>
    if isExternal (← getEnv) c then
      return s!"{c}.\{{us}}"
    else
      let usSuffix := if us.isEmpty then "" else s!".\{{us}}"
      return "<" ++ (← constHash c) ++ usSuffix ++ ">"
  | .app f a =>
    if !e.hasLooseBVars then
      if let .const fn _ := e.getAppFn then
        if let some info ← getProjectionFnInfo? fn then
          if e.getAppNumArgs == info.numParams + 1 then
            let v ← whnf e.appArg!
            if let .const vc _ := v.getAppFn then
              if let some (.ctorInfo ci) := (← getEnv).find? vc then
                if v.getAppNumArgs == ci.numParams + ci.numFields then
                  return ← canon (v.getArg! (ci.numParams + info.i))
    return s!"({← canon f} {← canon a})"
  | .lam _ t b _ => return s!"λ{← canon t}.{← canon b}"
  | .forallE _ t b _ => return s!"∀{← canon t}.{← canon b}"
  | .letE _ _ v b _ => canon (b.instantiate1 v)
  | .lit (.natVal n) => return toString n
  | .lit (.strVal s) => return s.quote
  | .mdata _ x => canon x
  | .proj s i x =>
    if !x.hasLooseBVars then
      let v ← whnf x
      if let .const vc _ := v.getAppFn then
        if let some (.ctorInfo ci) := (← getEnv).find? vc then
          if v.getAppNumArgs == ci.numParams + ci.numFields then
            return ← canon (v.getArg! (ci.numParams + i))
    return s!"proj.{i}({← constHash s},{← canon x})"

/-- Canonical hash of a non-external constant, independent of its declaration name. -/
partial def constHash (c : Name) : HashM String := do
  if let some h := (← get).hashes[c]? then return h
  modify fun s => { s with hashes := s.hashes.insert c "rec" }
  let info ← getConstInfo c
  let isProof ← Meta.isProp info.type
  let body ← if isProof then
      pure s!"prop:{← canon info.type}"
    else match info with
      | .defnInfo d => pure s!"def:{← canon d.value}"
      | .thmInfo t => pure s!"prop:{← canon t.type}"
      | .inductInfo ind =>
        let ctors ← ind.ctors.mapM fun k => do
          let ci ← getConstInfo k
          canon ci.type
        pure s!"ind:{ind.numParams}:{← canon ind.type}:[{",".intercalate ctors}]"
      | .ctorInfo ct =>
        pure s!"ctor:{ct.cidx}:{← constHash ct.induct}"
      | .recInfo rc =>
        pure s!"recInfo:{← canon rc.type}"
      | .axiomInfo ax =>
        pure s!"ax:{ax.name}:{← canon ax.type}"
      | .opaqueInfo op =>
        pure s!"opaque:{op.name}:{← canon op.type}"
      | .quotInfo q =>
        pure s!"quot:{q.name}"
  let h := digestString body
  modify fun s => { s with hashes := s.hashes.insert c h }
  return h
end

/-- Compute the canonical value hash of a closed expression. -/
def hashExpr (e : Expr) : MetaM String := do
  let eWhnf ← whnf (← instantiateMVars e)
  let (s, _) ← (canon eWhnf).run {}
  return digestString s!"expr:{s}"

/-- Compute the canonical definition hash of a `(Shape, problem)` pair of closed expressions. -/
def hashShapeAndProblem (shapeExpr probExpr : Expr) : MetaM String := do
  let shapeWhnf ← whnf (← instantiateMVars shapeExpr)
  let probWhnf ← whnf (← instantiateMVars probExpr)
  let ((sCanon, pCanon), _) ← (do
    let sc ← canon shapeWhnf
    let pc ← canon probWhnf
    return (sc, pc)).run {}
  return digestString s!"shape:{sCanon}|problem:{pCanon}"

/-- Compute the canonical definition hash of a closed `SigabaNeo.Assumption` expression
(ignoring `Assumption.H`). -/
def hashAssumptionExpr (aExpr : Expr) : MetaM String := do
  let shapeExpr := mkApp (mkConst ``SigabaNeo.Assumption.Shape) aExpr
  let probExpr := mkApp (mkConst ``SigabaNeo.Assumption.problem) aExpr
  hashShapeAndProblem shapeExpr probExpr

private partial def evalClosedNat (e : Expr) : MetaM Nat := do
  let w ← whnf e
  if let some n := w.rawNatLit? then return n
  if w.isConstOf ``Nat.zero then return 0
  if w.isAppOfArity ``Nat.succ 1 then return (← evalClosedNat (w.getArg! 0)) + 1
  throwError s!"cannot reduce assumption count ({w.ctorName}) to a concrete Nat"

/-- Extract the closed `Assumption` expressions `P.assumptions 0, …, P.assumptions (k - 1)` from a
problem's `Fin k → Assumption` table. -/
def problemAssumptionExprs (assumptionsConst : Name) : MetaM (Array Expr) := do
  let info ← getConstInfo assumptionsConst
  let ty ← whnf info.type
  let .forallE _ dom _ _ := ty
    | throwError s!"{assumptionsConst} is not an indexed assumption family"
  let dom ← whnf dom
  unless dom.isAppOfArity ``Fin 1 do
    throwError s!"expected `Fin k` index on {assumptionsConst}"
  let kVal ← evalClosedNat dom.appArg!
  let mut out := #[]
  for idx in [:kVal] do
    let ltProp := mkAppN (mkConst ``LT.lt [.zero])
      #[mkConst ``Nat, mkConst ``instLTNat, toExpr idx, toExpr kVal]
    let ltPf ← mkDecideProof ltProp
    let finVal := mkApp3 (mkConst ``Fin.mk) (toExpr kVal) (toExpr idx) ltPf
    out := out.push (mkApp (mkConst assumptionsConst) finVal)
  return out

/-- Extract the hashes of every entry in a problem's `Fin k → Assumption` table `P.assumptions`. -/
def hashProblemAssumptions (assumptionsConst : Name) : MetaM (Array String) := do
  let exprs ← problemAssumptionExprs assumptionsConst
  exprs.mapM hashAssumptionExpr

end SigabaNeo.AssumptionHash
