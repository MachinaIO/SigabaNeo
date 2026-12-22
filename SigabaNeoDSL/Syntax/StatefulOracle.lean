import SigabaNeoDSL.Syntax.Script
import SigabaNeoDSL.Vocab.StatefulOracle

/-!
# Direct oracle definitions

Compile state declarations and algorithm bodies to one typed `StatefulOracle` at each κ.
Only the inputs and outputs cross the bit-string boundary. A body is a sequence of
ordinary lets (including updates) and PMF binds returning a reply and the final state.
-/

namespace SigabaNeo.DSL.Surface

open Lean

declare_syntax_cat sgb_field (behavior := both)
syntax (name := fieldValue) ident " : " term " := " term : sgb_field
syntax (name := fieldUniform) ident " ← " "$ " term : sgb_field
syntax (name := fieldDraw) ident " : " term " ← " term : sgb_field

declare_syntax_cat sgb_action (behavior := both)
declare_syntax_cat sgb_actions (behavior := both)
syntax sgbAction := atomic(sgb_action) <|> term
syntax (name := actions) many1Indent(sgbAction ";"?) : sgb_actions
syntax (name := aUniform) ident " ← " "$ " term : sgb_action
syntax (name := aDraw) ident " ← " term : sgb_action
syntax (name := aLet) "let " ident " := " term : sgb_action
syntax (name := aSet) ident (ppSpace term:max)? " := " term : sgb_action
syntax (name := aIf) "if " term " then " sgb_actions " else " sgb_actions : sgb_action
syntax (name := aMatch) "match " term " with" (ppLine " | " term " => " sgb_actions)+ : sgb_action

syntax sgbMethod := ident "(" sgbVar,* ")" (" : " term)? " := " sgb_actions

namespace DirectOracle

/-- State variables occur in declaration order in the internal tuple. -/
structure Field where
  name : Ident
  ty : Term
  init : Term
  draw : Bool

def field (f : Syntax) : MacroM Field := do
  if f.getKind == ``fieldUniform then
    return ⟨⟨f[0]⟩, ⟨f[3]⟩, ← `(SigabaNeo.DSL.uniform $(⟨f[3]⟩)), true⟩
  return ⟨⟨f[0]⟩, ⟨f[2]⟩, ⟨f[4]⟩, f.getKind == ``fieldDraw⟩

def checkFresh (fs : Array Field) (pat : Syntax) : MacroM Unit := do
  for f in fs do
    if mentions pat f.name.getId.eraseMacroScopes then
      Macro.throwErrorAt pat s!"cannot shadow oracle state '{f.name.getId}'"

def stateTuple (fs : Array Field) : MacroM Term :=
  tuplePat (fs.map fun f ↦ ⟨f.name.raw⟩)

def initial (fs : Array Field) : MacroM Term := do
  let t ← stateTuple fs
  fs.foldrM (fun f k => do
    if f.draw then
      `(PMF.bind $f.init fun ($(f.name):ident : $f.ty) => $k)
    else
      `(let $(f.name):ident : $f.ty := $f.init; $k)) (← `(PMF.pure $t))

/-- The final expression returns a value. Other statements update the lexical state
or bind a draw, so repeated operations see the latest value in each branch. -/
partial def body (fs : Array Field) (block : Syntax) : MacroM Term := do
  let items := block[0].getArgs.map fun it ↦ it[0][0]
  let some last := items.back? | Macro.throwErrorAt block "expected an oracle reply"
  let result ← match last.getKind with
    | ``aIf => do
      let yes ← body fs last[3]
      let no ← body fs last[5]
      `(if $(⟨last[1]⟩) then $yes else $no)
    | ``aMatch => do
      let alts ← last[3].getArgs.mapM fun alt => do
        checkFresh fs alt[1]
        let rhs ← body fs alt[3]
        `(Lean.Parser.Term.matchAltExpr| | $(⟨alt[1]⟩):term => $rhs)
      `(match $(⟨last[1]⟩):term with $alts:matchAlt*)
    | ``aUniform | ``aDraw | ``aSet | ``aLet =>
      Macro.throwErrorAt last "an oracle algorithm ends with its reply"
    | _ => `(PMF.pure ($(⟨last⟩), $(← stateTuple fs)))
  items.pop.foldrM (fun it k => do
    match it.getKind with
    | ``aUniform | ``aDraw =>
      checkFresh fs it[0]
      let d ← if it.getKind == ``aUniform then `(SigabaNeo.DSL.uniform $(⟨it[3]⟩))
        else pure (⟨it[2]⟩ : Term)
      `(PMF.bind $d fun $(⟨it[0]⟩):ident => $k)
    | ``aLet =>
      checkFresh fs it[1]
      `(let $(⟨it[1]⟩):ident := $(⟨it[3]⟩); $k)
    | ``aSet =>
      let some f := fs.find? (·.name.getId.eraseMacroScopes == it[0].getId.eraseMacroScopes)
        | Macro.throwErrorAt it[0] "not an oracle state variable"
      let value : Term := ⟨it[3]⟩
      let e ← if it[1].isNone then pure value
        else `(SigabaNeo.DSL.PartialMap.set $(f.name):ident $(⟨it[1][0]⟩) $value)
      `(let $(f.name):ident : $f.ty := $e; $k)
    | _ => Macro.throwErrorAt it "only the last statement can return a reply") result

/-- A method for the state machine. The wire uses one word for a single argument,
otherwise a flat tuple, exactly as in a game calling an oracle algorithm. -/
def method (fs : Array Field) (stateTy : Term) (m : Syntax) : MacroM Term := do
  let args : Array (TSyntax ``sgbVar) := m[2].getSepArgs.map (⟨·⟩)
  let names := args.map varName
  let mut seen := #[]
  for x in names do
    checkFresh fs x
    if seen.contains x.getId then Macro.throwErrorAt x "duplicate algorithm argument"
    seen := seen.push x.getId
  let fields ← stateTuple fs
  let ansTy : Term ← if m[4].isNone then `(_) else pure ⟨m[4][1]⟩
  let computation ← body fs m[6]
  let result ← `(SigabaNeo.DSL.StatefulOracle.encode ($computation : PMF ($ansTy × $stateTy)))
  let onValid ← if fs.isEmpty then pure result
    else `(match sgbState with | $fields => $result)
  let bad ← `(PMF.pure ([], sgbState))
  let words : Array Term ← names.mapM fun _ => withFreshMacroScope `(sgbWord)
  let mut decode := onValid
  for (a, w) in (args.zip words).reverse do
    let x := varName a
    let ty ← varType a
    let ty ← if ty.raw.isIdent && ty.raw.getId.eraseMacroScopes == `α
      then `(SigabaNeo.DSL.Bits) else pure ty
    decode ← `(match (SigabaNeo.DSL.fromBits $w : Option $ty) with
      | some $x:ident => $decode
      | none => $bad)
  `(fun (sgbQuery : SigabaNeo.DSL.Bits) (sgbState : $stateTy) =>
      match SigabaNeo.DSL.StatefulOracle.inputs $(quote names.size) sgbQuery with
      | some [$words,*] => $decode
      | _ => $bad)

/-- Parameter values for the generated model, including implicit and instance binders. -/
def params (bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) : MacroM (Array Term) := do
  let mut args := #[]
  for b in bs do
    match b with
    | `(bracketedBinder| ($xs:ident* : $_)) | `(bracketedBinder| {$xs:ident* : $_}) =>
      for x in xs do args := args.push (⟨x.raw⟩ : Term)
    | `(bracketedBinder| [$x:ident : $_]) => args := args.push ⟨x.raw⟩
    | `(bracketedBinder| [$_]) => args := args.push (← `(inferInstance))
    | _ => Macro.throwErrorAt b "expected a typed oracle parameter"
  return args

end DirectOracle
end SigabaNeo.DSL.Surface
