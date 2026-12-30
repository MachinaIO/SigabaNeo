import SigabaNeoStd.Circuit.Asymptotic
import SigabaNeo.Trusted.Check

/-!
# Extracting a certified asymptotic objective

Read constructor terms by kernel reduction. In particular the report never runs
a submission's compiled code to obtain a comparison key or even an input formula.
-/

namespace SigabaNeo.Circuit.Report
open Lean Lean.Meta
open SigabaNeo.Paper.Inspect (head listOf)

/-- Only the integer interpretation may occur in a NAND certificate. -/
private def sizeExpr : Size → Expr
  | .const n => mkApp (mkConst ``Size.const) (toExpr n)
  | .kappa => mkConst ``Size.kappa
  | .var x => mkApp (mkConst ``Size.var) (toExpr x)
  | .add a b => mkApp2 (mkConst ``Size.add) (sizeExpr a) (sizeExpr b)
  | .mul a b => mkApp2 (mkConst ``Size.mul) (sizeExpr a) (sizeExpr b)
  | .clog2 a => mkApp (mkConst ``Size.clog2) (sizeExpr a)
  | .pow2 a => mkApp (mkConst ``Size.pow2) (sizeExpr a)
  | .nthRoot q a => mkApp2 (mkConst ``Size.nthRoot) (toExpr q) (sizeExpr a)

local instance : ToExpr Size where
  toTypeExpr := mkApp (mkConst ``Size) (mkConst ``Size.Kind.exact)
  toExpr := sizeExpr

private def stringLiteral (e : Expr) : CoreM String := do
  let some s := getStringValue? (← head e) | throwError "expected a closed string"
  return s

private partial def readSize (e : Expr) : CoreM Size := withIncRecDepth do
  let t ← head e
  if t.isAppOfArity ``Size.const 1 then return .const (← Fixed.Inspect.number t.appArg!)
  if t.isConstOf ``Size.kappa then return .kappa
  if t.isAppOfArity ``Size.var 1 then return .var (← stringLiteral t.appArg!)
  if t.isAppOfArity ``Size.add 2 then
    return .add (← readSize (t.getArg! 0)) (← readSize t.appArg!)
  if t.isAppOfArity ``Size.mul 2 then
    return .mul (← readSize (t.getArg! 0)) (← readSize t.appArg!)
  if t.isAppOfArity ``Size.clog2 1 then return .clog2 (← readSize t.appArg!)
  if t.isAppOfArity ``Size.pow2 1 then return .pow2 (← readSize t.appArg!)
  if t.isAppOfArity ``Size.nthRoot 2 then
    return .nthRoot (← Fixed.Inspect.number (t.getArg! 0)) (← readSize t.appArg!)
  throwError "expected a closed Size formula"

local instance : ToExpr Rate where
  toTypeExpr := mkConst ``Rate
  toExpr r := mkApp2 (mkConst ``Rate.mk) (toExpr r.d) (toExpr r.e)

/-- Read only the rates. The actual functions and their proofs stay in the
kernel-checked declaration, which the search holds fixed across candidates. -/
private def readParameters (arg : Expr) : MetaM (List (String × Rate) × List (String × Json)) := do
  if arg.isConstOf ``NandParameters.empty then return ([], [])
  let some name := arg.constName? | throwError "expected a named NAND parameter environment"
  let env ← getEnv
  let some owner := Check.moduleOf? env name | throwError "unknown NAND parameter module"
  let expr := mkApp (mkConst ``NandParameters.rates) arg
  let rates ← listOf expr fun e ↦ do
    let t ← head e
    unless t.isAppOfArity ``Prod.mk 4 do throwError "expected a named growth rate"
    let r ← head t.appArg!
    unless r.isAppOfArity ``Rate.mk 2 do throwError "expected a rate constructor"
    let d ← Fixed.Inspect.number (r.getArg! 0)
    let l ← Fixed.Inspect.number r.appArg!
    return (← stringLiteral (t.getArg! 2), Rate.mk d l)
  match Kernel.isDefEq env {} expr (toExpr rates) with
  | .ok true => pure ()
  | .ok false => throwError "the NAND parameter rates do not match their declaration"
  | .error err => throwError "{err.toMessageData (← getOptions)}"
  let info := rates.map fun (x,r) => Json.mkObj
    [("name", toJson x), ("kappa", toJson r.d), ("log", toJson r.e)]
  return (rates, [("parameters", Json.mkObj
    [("declaration", toJson name), ("module", toJson owner), ("rates", toJson info)])])

private def readCosts (owner cert : Name) (data : DefinitionVal) :
    MetaM (List (String × Size) × List (String × Rate) × List (String × Json)) := do
  let env ← getEnv
  let some (.thmInfo proof) := env.find? cert
    | throwError "missing cost theorem {cert}, expected {data.name}.HasNandCosts [...]"
  let target := if data.type.consumeMData.isAppOfArity ``Fixed.Submission 1 then
      ``Fixed.Submission.HasNandCosts else ``Submission.HasNandCosts
  let ty := proof.type.consumeMData
  unless Check.moduleOf? env cert == some owner && proof.levelParams.isEmpty &&
      ty.isAppOf target && ty.getAppNumArgs ≥ 3 &&
      ty.appFn!.appFn!.appArg!.consumeMData.isConstOf data.name do
    throwError "{cert} must certify {data.name}.HasNandCosts in {owner}"
  for ax in ← collectAxioms cert do
    unless Check.standardAxioms.contains ax do throwError "{cert} depends on the axiom {ax}"
  let arg := ty.appArg!.consumeMData
  let (rates, params) ← readParameters arg
  let rows ← listOf ty.appFn!.appArg! fun e ↦ do
    let t ← head e
    unless t.isAppOfArity ``Prod.mk 4 do throwError "expected an algorithm and a Size formula"
    return (← stringLiteral (t.getArg! 2), ← readSize t.appArg!)
  let expected ← mkAppM target #[mkConst data.name, toExpr rows, arg]
  match Kernel.isDefEq env {} ty expected with
  | .ok true => return (rows, rates, params)
  | .ok false => throwError "cost theorem does not match the submitted NAND circuits"
  | .error err => throwError "{err.toMessageData (← getOptions)}"

/-- Report the actual powers, including public parameters. Their aggregate
order is derived from the rates rather than supplied as an extra coefficient. -/
private def termJson (t : Asymptotic.Factor ×ₗ ℕ) : Json := Id.run do
  let mut roots := #[]
  let mut quasi := 0
  let mut index := 0
  let mut log := 0
  for x in Asymptotic.Factor.base (ofLex t).1 do
    let (axis, n) := ofLex x
    match axis with
    | .power r _ => roots := roots.push (toJson [r.num.toNat, r.den, n])
    | .quasi => quasi := n
    | .index => index := n
    | .log => log := n
  let vars := Asymptotic.Factor.vars (ofLex t).1
  let fields := [("roots", .arr roots), ("logSquared", toJson quasi),
    ("kappa", toJson index), ("log", toJson log), ("coefficient", toJson (ofLex t).2)]
  if vars.isEmpty then return Json.mkObj fields
  return Json.mkObj (("variables", toJson (vars.map ofLex)) :: fields)

def asymptoticReport (c p owner pm : Name) (data : DefinitionVal)
    (selected : Option (List String)) : MetaM Json := do
  let cert := c ++ `nandCosts
  let (rows, rates, params) ← readCosts owner cert data
  let some costs := asymptoticCosts rows selected rates
    | throwError "missing, empty or duplicate name, or unsupported asymptotic Size formula"
  let metadata := Json.mkObj (params ++ [("module", toJson owner), ("theorem", toJson c),
    ("problem", toJson p), ("problemModule", toJson pm), ("certificate", toJson cert)])
  let algorithms := costs.map fun (name, xs) ↦
    Json.mkObj [("name", toJson name), ("terms", toJson (xs.map termJson))]
  return Json.mkObj [("schema", "sigaba-asymptotic-cost/1"), ("unit", "NAND"),
    ("backend", "submitted"), ("submission", metadata), ("errors", .arr #[]),
    ("algorithms", toJson algorithms)]

end SigabaNeo.Circuit.Report
