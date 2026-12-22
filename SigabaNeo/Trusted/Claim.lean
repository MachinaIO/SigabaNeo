import SigabaNeo.Trusted.Check

/-!
Private adapter for the generic claim regression suite. Only this adapter uses
`claim.json`, `Definitions/Def_*.lean`, named hypotheses and refutations. A hypothesis
axiom is allowed only when its type is exactly a listed premise of a non-negated claim.
None of those rules apply to closed project submissions.
-/

open Lean Elab Command

namespace SigabaNeo.Check.Claim

/-- A hypothesis: `H` or `¬ H`, built from the name. -/
def hypType (h : String) : Expr :=
  if h.startsWith "¬ " then mkApp (mkConst ``Not) (mkConst (h.drop 2).toString.toName)
  else mkConst h.toName

def hypName (h : String) : Name := (if h.startsWith "¬ " then (h.drop 2).toString else h).toName

def binderName (i : Nat) : Name :=
  .mkSimple ("h" ++ (toString i).map fun c => Char.ofNat (0x2080 + (c.toNat - '0'.toNat)))

/-- A claim, built from names: `∀ (h₀ : H₀) …, C`, `C` = `T` or `¬ T`, negated as a whole or
not. -/
def claimType (target : Name) (hyps : Array String) (refute negated : Bool) : Expr := Id.run do
  let mut e := if refute then mkApp (mkConst ``Not) (mkConst target) else mkConst target
  for i in (List.range hyps.size).reverse do
    e := .forallE (binderName i) (hypType hyps[i]!) e .default
  return if negated then mkApp (mkConst ``Not) e else e

def claimText (target : Name) (hyps : Array String) (refute negated : Bool) : String :=
  let c := " → ".intercalate ((hyps.map fun h => if h.startsWith "¬ " then s!"({h})" else h).toList ++
    [if refute then s!"¬ {target}" else toString target])
  if negated then s!"¬ ({c})" else c

/-- The hypotheses whose variable occurs in the proof applied to fresh variables. -/
def referencedHypotheses (env : Environment) (v : TheoremVal) (k : Nat) : IO (Array String) :=
  runCore env <| Meta.MetaM.run' <| Meta.forallBoundedTelescope v.type k fun xs _ => do
    let body := (mkAppN v.value xs).headBeta
    return (List.range xs.size).toArray.filterMap fun i =>
      if body.containsFVar xs[i]!.fvarId! then some (binderName i).toString else none

def check (claimDir : System.FilePath) (module thm : Name) : IO Json := do
  let mut problems : Array String := #[]
  let reject (ps : Array String) : Json :=
    Json.mkObj [("verdict", "rejected"), ("problems", Json.arr (ps.map Json.str))]
  -- The claim.
  let claim ← IO.ofExcept (Json.parse (← IO.FS.readFile (claimDir / "claim.json")))
  let target := (← IO.ofExcept (claim.getObjValAs? String "target")).toName
  let hyps ← IO.ofExcept (claim.getObjValAs? (Array String) "hypotheses")
  if (claim.getObjVal? "submissionTheorem").isOk then
    return reject #["generic claims cannot specify a submission theorem, use sigaba verify"]
  let mut defs : Array Name := #[]
  for e in ← (claimDir / "Definitions").readDir do
    if e.fileName.startsWith "Def_" && e.fileName.endsWith ".lean" then
      let m : Name := .str `Definitions (e.fileName.take (e.fileName.length - 5)).toString
      defs := defs.push m
      let copy : System.FilePath := "Definitions" / e.fileName
      unless (← copy.pathExists) && (← IO.FS.readBinFile copy) == (← IO.FS.readBinFile e.path) do
        problems := problems.push s!"{copy} is not the claim's {e.path}"
  if defs.isEmpty then return reject #[s!"{claimDir}/Definitions has no Def_*.lean"]
  let env ← try importModules #[{ module }] {} catch e => return reject (problems.push s!"cannot load: {e}")
  -- The claim's modules and constants.
  let localDir := ((← IO.currentDir) / ".lake" / "build").toString ++ "/"
  let mut isLocal : NameSet := {}
  for m in env.header.moduleNames do
    if (← findOLean m).toString.startsWith localDir then isLocal := isLocal.insert m
  -- The definitions and their imports are supplied by the author of a generic claim.
  let mut defClosure : NameSet := {}
  let mut todo := defs.toList
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if defClosure.contains m then continue
    defClosure := defClosure.insert m
    if let some i := env.getModuleIdx? m then
      if let some d := env.header.moduleData[i.toNat]? then
        todo := d.imports.toList.map (·.module) ++ todo
  -- Keep the definition/proof boundary even when replaying both sides together.
  for m in env.header.moduleNames do
    if isLocal.contains m && !defs.contains m && defClosure.contains m then
      problems := problems.push s!"the claim's definitions import {m}, which is built in the workspace"
  let others := env.header.moduleNames.filter fun m =>
    (isLocal.contains m && !defs.contains m) ||
    ((m.getRoot == `SigabaNeoStd || m.getRoot == `SigabaNeoDSL) &&
      !defClosure.contains m)
  for n in #[target] ++ hyps.map hypName do
    unless (moduleOf? env n).any fun m => defs.contains m && isLocal.contains m do
      problems := problems.push s!"{n} is not declared by the claim's definitions"
  -- The theorem.
  let some (.thmInfo v) := env.find? thm
    | return reject (problems.push s!"there is no theorem {thm}")
  let forms := [(false, false), (true, false), (false, true), (true, true)]
  let form := forms.find? fun (r, n) => v.levelParams.isEmpty && v.type == claimType target hyps r n
  if form.isNone then problems := problems.push s!"the type of {thm} is none of the claims"
  let checked ← try replayModules env others
    catch e => return reject (problems.push s!"kernel replay failed: {e}")
  let axs ← proofAxioms checked thm
  let mut axiomRefs : Array Nat := #[]
  for a in axs do
    let i? := match env.find? a with
      | some (.axiomInfo ax) => if ax.levelParams.isEmpty then
          (List.range hyps.size).find? fun i => ax.type == hypType hyps[i]! else none
      | _ => none
    match i?, form with
    | some i, some (_, false) => axiomRefs := axiomRefs.push i
    | _, _ => unless standardAxioms.contains a do
        problems := problems.push s!"{thm} depends on the axiom {a}"
  let some (refute, negated) := form | return reject problems
  unless problems.isEmpty do return reject problems
  -- `H → T` and `¬(H → ¬T)` prove T; `H → ¬T` and `¬(H → T)` refute it.
  let byBinder ← if negated then pure #[] else referencedHypotheses env v hyps.size
  let refs := (List.range hyps.size).toArray.filterMap fun i =>
    let n := (binderName i).toString
    if byBinder.contains n || axiomRefs.contains i then some n else none
  let result : List (String × Json) := [
    ("verdict", "verified"), ("claim", (← IO.FS.realPath claimDir).toString),
    ("established", claimText target hyps refute negated),
    ("outcome", if refute == negated then "proved" else "refuted"),
    ("axioms", Json.arr ((axs.filter standardAxioms.contains).map (Json.str ·.toString))),
    ("hypothesisAxioms", Json.arr ((axs.filter (!standardAxioms.contains ·)).map (Json.str ·.toString))),
    ("referencedHypotheses", Json.arr (refs.map Json.str))]
  return Json.mkObj result

def report (j : Json) : String :=
  let s (k : String) := (j.getObjValAs? String k).toOption.getD ""
  let l (k : String) := ", ".intercalate ((j.getObjValAs? (Array String) k).toOption.getD #[]).toList
  if s "verdict" == "verified" then
    s!"sigaba-neo: verified\nclaim: {s "claim"}\nestablished: {s "established"}\n\
      outcome: {s "outcome"}\naxioms: {l "axioms"}\nhypothesis axioms: {l "hypothesisAxioms"}\n\
      referenced hypotheses: {l "referencedHypotheses"}"
  else s!"sigaba-neo: rejected\n{"\n".intercalate ((j.getObjValAs? (Array String) "problems").toOption.getD #[]).toList}"

def run (claimDir module thm : String) : CommandElabM Unit := do
  let j ← liftCoreM (liftM (do
    let j ← check claimDir module.toName thm.toName
    IO.FS.writeFile "result.json" (j.pretty ++ "\n")
    return j : IO Json))
  logInfo (report j)

syntax (name := sigabaNeoCheck) "#sigaba_neo_check " str (ppSpace str str)? : command

elab_rules : command
  | `(#sigaba_neo_check $d:str) => run d.getString "Claim" "Claim.proof"
  | `(#sigaba_neo_check $d:str $m:str $t:str) => run d.getString m.getString t.getString

end SigabaNeo.Check.Claim
