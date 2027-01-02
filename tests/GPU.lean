import SigabaNeo.Trusted.Check
import SigabaNeoStd.GPU.PTX
import SigabaNeoStd.GPU.PTX.EntryText

/-!
# Audit a GPU implementation against a submission chosen by the caller

The accepted goal is reconstructed from the bound submission. No theorem
name, parameter list, predicate or circuit supplied by a CUDA catalog can
change the goal. The runtime and MP12 proofs have separate regression tests.
-/

open Lean SigabaNeo.Check

namespace GPUAudit

structure Request where
  owner : Name
  submission : Name
  proofModule : Name
  backend : Name
  images : Name
  certificate : Name

private def closedDef (env : Environment) (n : Name) : IO DefinitionVal := do
  let some (.defnInfo d) := env.find? n | throw (IO.userError s!"expected definition {n}")
  unless d.levelParams.isEmpty && d.safety == .safe do
    throw (IO.userError s!"expected a closed safe definition {n}")
  return d

/-- Use the complete type, including every binder. Even a true implication
with an extra premise cannot be registered as an unconditional theorem. -/
def checkType (actual expected : Expr) : Except String Unit := do
  unless actual.consumeMData == expected do
    throw "expected the exact GPU family goal for the selected submission, backend and images"

private def goal (ty : Expr) (r : Request) : Except String Expr := do
  let args := #[mkConst (r.submission ++ `data), mkConst r.backend, mkConst r.images]
  let ty := ty.consumeMData
  if ty.isAppOfArity `SigabaNeo.Fixed.Submission 1 then
    return mkAppN (mkConst `SigabaNeo.Hardware.FixedCorrect) (ty.getAppArgs ++ args)
  if ty.isAppOfArity `SigabaNeo.Submission 2 then
    return mkAppN (mkConst `SigabaNeo.Hardware.GrowingCorrect) (ty.getAppArgs ++ args)
  throw "expected a checked submission"

private def runtime : System.FilePath := "SigabaNeoStd/Lattices/GPU/cuda/generated/runtime.ptx"

private def modules : List System.FilePath :=
  [runtime, "SigabaNeoStd/Lattices/GPU/Trapdoor/cuda/generated/mp12.ptx"]

private def entryIndex (sources : List String) : List (String × String) :=
  sources.flatMap fun src =>
    ((src.splitOn "\n.visible .entry ").drop 1).filterMap fun e =>
      match e.splitOn "(" with
      | name :: _ :: _ => some (name, src)
      | _ => none

/-- Each symbol must occur once across the selected modules, including
within a single module. Compare the whole module or the entry and all its
helper functions. There is no fallback directory. -/
private def matchesImage (entries : List (String × String)) (symbol text : String) : Bool := Id.run do
  if symbol.isEmpty || !symbol.toList.all (fun c => c.isAlphanum || c == '_') then return false
  let [(_, source)] := entries.filter (·.1 == symbol) | return false
  return source == text || (SigabaNeo.Hardware.isolateEntry source symbol).toOption == some text

private def checkImages (env : Environment) (name : Name) : IO (List String) := do
  let entries := entryIndex (← modules.mapM IO.FS.readFile)
  let mut values := (← closedDef env name).value.consumeMData
  let mut seen : List String := []
  while values.isAppOfArity ``List.cons 3 do
    let some n := values.appFn!.appArg!.consumeMData.constName?
      | throw (IO.userError s!"{name} must list named artifacts")
    let art := (← closedDef env n).value.consumeMData
    unless art.isAppOfArity `SigabaNeo.Hardware.Artifact.mk 2 do
      throw (IO.userError s!"expected a literal artifact {n}")
    let .lit (.strVal symbol) := art.appFn!.appArg!.consumeMData
      | throw (IO.userError s!"expected a literal symbol for {n}")
    let payload := art.appArg!.consumeMData
    unless payload.isAppOfArity ``String.toUTF8 1 do
      throw (IO.userError s!"expected a PTX text binding for {n}")
    let some textName := payload.appArg!.consumeMData.constName?
      | throw (IO.userError s!"unnamed PTX text for {n}")
    let .lit (.strVal text) := (← closedDef env textName).value.consumeMData
      | throw (IO.userError s!"expected compiled PTX literal {textName}")
    unless !seen.contains symbol && matchesImage entries symbol text do
      throw (IO.userError s!"duplicate, stale or unknown runtime image {symbol}")
    seen := symbol :: seen
    values := values.appArg!.consumeMData
  unless !seen.isEmpty && values.isAppOfArity ``List.nil 1 do
    throw (IO.userError s!"{name} must be a nonempty list of runtime artifacts")
  return seen

private def validate (env : Environment) (r : Request) : IO Unit := do
  let data ← closedDef env (r.submission ++ `data)
  let _ ← closedDef env r.backend
  let some (.thmInfo h) := env.find? r.certificate
    | throw (IO.userError s!"missing GPU theorem {r.certificate}")
  unless h.levelParams.isEmpty do throw (IO.userError "polymorphic GPU theorem")
  IO.ofExcept (checkType h.type (← IO.ofExcept (goal data.type r)))
  discard <| checkImages env r.images

def audit (r : Request) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := r.proofModule}] {} (loadExts := false)
  let _ ← IO.ofExcept (bindSubmission env r.owner r.submission)
  for n in [`SigabaNeo.Hardware.FixedCorrect, `SigabaNeo.Hardware.GrowingCorrect,
            `SigabaNeo.Hardware.Device.Correct] do
    unless moduleOf? env n == some `SigabaNeoStd.GPU.Family do
      throw (IO.userError s!"missing GPU family vocabulary {n}")
  unless moduleOf? env r.certificate == some r.proofModule do
    throw (IO.userError s!"expected {r.certificate} in {r.proofModule}")
  validate env r
  -- Replay the complete implementation and proof closure outside the
  -- trusted base, including the submitting project's auxiliary modules.
  let base ← importModules #[{module := `SigabaNeo.Trusted.Check},
    {module := `SigabaNeo.Trusted.Circuit.Controller}, {module := `Mathlib}] {} (loadExts := false)
  let trusted := NameSet.ofList base.header.moduleNames.toList
  let replay := env.header.moduleNames.filter (!trusted.contains ·)
  unless replay.contains r.proofModule && replay.contains r.owner do
    throw (IO.userError "the submission and proof must both be replayed")
  let checked ← replayModules env replay
  validate checked r
  for n in [r.submission, r.submission ++ `data, r.backend, r.images, r.certificate] do
    for ax in ← proofAxioms checked n do
      unless standardAxioms.contains ax do throw (IO.userError s!"{n} depends on {ax}")
  IO.println s!"Verified GPU family {r.backend} for {r.submission} at every index"

private def selfTest : IO Unit := do
  let r : Request := ⟨`A, `A.submission, `M, `M.gpu, `M.images, `M.cert⟩
  for t in [mkApp (mkConst `SigabaNeo.Fixed.Submission) (mkConst `problem),
            mkApp2 (mkConst `SigabaNeo.Submission) (mkConst `primitive) (mkConst `registry)] do
    let target ← IO.ofExcept (goal t r)
    IO.ofExcept (checkType target target)
    let other ← IO.ofExcept (goal t {r with submission := `M.customProfile})
    let backend ← IO.ofExcept (goal t {r with backend := `M.other})
    let images ← IO.ofExcept (goal t {r with images := `M.outdated})
    for bad in [other, backend, images, mkForall `h .default (mkConst ``False) target,
        mkForall `k .default (mkConst ``Nat)
          (mkForall `h .default (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) (mkBVar 0) (mkNatLit 136)) target),
        mkConst `SigabaNeo.Hardware.Agreement, mkConst `Eq,
        mkApp (mkConst `Executes) (mkNatLit 136)] do
      if (checkType bad target).isOk then throw (IO.userError "accepted a different goal")
  let current := fun sources => matchesImage (entryIndex sources)
  let sample := ".version 9.1\n.target sm_80\n.address_size 64\n.visible .entry test(\n)\n{\n ret;\n}\n"
  unless current [sample] "test" sample && !current [sample] "other" sample &&
      !current [sample] "test" (sample.replace "ret;" "exit;") &&
      !current [sample ++ sample] "test" (sample ++ sample) &&
      !current [sample] "test(\n)\n{\n ret;\n}\n" sample &&
      !current [sample, sample] "test" sample do
    throw (IO.userError "image identity regression")
  let sources ← modules.mapM IO.FS.readFile
  for src in sources do
    let _ :: first :: _ := src.splitOn "\n.visible .entry "
      | throw (IO.userError "missing runtime kernel")
    let symbol := (first.takeWhile (· != '(')).toString
    let literal ← IO.ofExcept (SigabaNeo.Hardware.isolateEntry src symbol)
    unless current sources symbol src && current sources symbol literal &&
        !current sources symbol (literal ++ "\n") do
      throw (IO.userError s!"runtime image identity regression for {symbol}")
  -- Check a real, compiled submission. Its proof of exact NAND costs is
  -- a genuine closed theorem about this very submission, but proves no
  -- hardware claim.
  initSearchPath (← findSysroot)
  let owner := `SigabaNeoStd.Circuit.Examples.FixedSubmission
  let sub := `SigabaNeo.Fixed.Example.demo
  let env ← importModules #[{module := owner},
    {module := `SigabaNeoStd.Lattices.GPU.Runtime.Images}] {} (loadExts := false)
  let symbols ← checkImages env `SigabaNeo.Lattices.GPU.Runtime.images
  let source ← IO.FS.readFile runtime
  let entries := entryIndex [source]
  unless entries.length == symbols.length && entries.all (fun e => symbols.contains e.1) do
    throw (IO.userError "the Lean runtime bindings must cover every PTX entry exactly once")
  for symbol in symbols do
    let text ← IO.ofExcept (SigabaNeo.Hardware.isolateEntry source symbol)
    if (SigabaNeo.Hardware.PTX.decodePtx ⟨symbol, text.toUTF8⟩).isNone then
      throw (IO.userError s!"failed to decode the runtime ABI of {symbol}")
  IO.println s!"Matched and decoded {symbols.length} runtime PTX entries"
  let _ ← IO.ofExcept (bindSubmission env owner sub)
  let data ← closedDef env (sub ++ `data)
  let some (.thmInfo costs) := env.find? (sub ++ `costs)
    | throw (IO.userError "missing compiled test submission")
  let required ← IO.ofExcept (goal data.type {r with submission := sub})
  if (checkType costs.type required).isOk then
    throw (IO.userError "accepted a submission cost theorem as a device proof")
  if (bindSubmission env `WrongOwner sub).isOk then
    throw (IO.userError "accepted an unrelated submission owner")
  IO.println "GPU audit rejection tests passed (no submission verdict)"

end GPUAudit

def main (args : List String) : IO Unit := do
  match args with
  | ["--self-test"] => GPUAudit.selfTest
  | ["--submission", owner, u, mod, backend, images, thm] =>
    GPUAudit.audit ⟨owner.toName, u.toName, mod.toName, backend.toName, images.toName, thm.toName⟩
  | _ => throw (IO.userError
      "a GPU audit requires --submission OWNER SUBMISSION PROOF_MODULE BACKEND IMAGES THEOREM")
