import SigabaNeoStd.GPU.PTX.EntryText
import SigabaNeo.Trusted.Check

/-! Check the CUDA catalog without a submission or an approved problem. -/

open Lean SigabaNeo.Check

namespace GPUReplay

/-- Additional compiler shapes used by one launch family. -/
structure Variant where
  entry : String
  stem : String
  deriving FromJson

structure Root where
  id : String
  theoremName : Name
  equation : Bool := false
  bindings : Array String := #[]
  tapeModel : Option Name := none
  variants : Array Variant := #[]
  controllerCircuit : Option Name := none
  archivedProfile : Option (Nat × Nat) := none

structure Image where
  op : String
  native : Bool
  name : Name
  artifact : Name
  symbol : String

/-- Additional projections onto mathematical values and sampler laws.
The manifest covers the PTX bindings. These consequences have no extra images. -/
private def projections : Array Root :=
  let gpu := #[`Matrix.matrixAdd_mod, `Matrix.matrixSub_mod, `Matrix.matrixNegate_mod,
    `Rns.matrixScale_mod, `Rns.baseLift_mod, `Rns.centeredLift_mod,
    `WordOps.gadgetDecompose_digit, `WordOps.modulusSwitch_round, `WordOps.transpose_mod,
    `WordOps.rowSelectSum_mod, `WordOps.matrixMul_mod, `WordOps.matrixMul_gadget,
    `Product.rowDotProduct_mod, `Rns.negacyclicMul_ring,
    `WordOps.uniformIntervalSample_law, `WordOps.uniformResidueSample_law,
    `WordOps.gaussianSample_coeffLaw, `Rns.cbdSample_coeffLaw, `Rns.uniformSample_law]
  let all := (gpu.map fun n => `SigabaNeo.Lattices.GPU ++ n) ++
    #[`SigabaNeo.Lattices.Algo.Rejection.law_none, `SigabaNeo.Lattices.Algo.Rejection.law_some]
  all.map fun n => {id := "Projection", theoremName := n, equation := true}

private def catalogModule := `SigabaNeoStd.Lattices.GPU
private def catalogNamespace := `SigabaNeo.Lattices.GPU
private def compiledNamespace := catalogNamespace ++ `Trapdoor.Compiled
private def samplerDir : System.FilePath := "SigabaNeoStd/Lattices/GPU/Trapdoor"
private def catalogPath := "SigabaNeoStd/Lattices/GPU/cuda/catalog.json"

private def readImages : IO (Array Image) := do
  let data ← IO.ofExcept <| Json.parse (← IO.FS.readFile catalogPath)
  let modules ← IO.ofExcept <| data.getObjValAs? (Array Json) "modules"
  let mut out := #[]
  for item in modules do
    let native := (item.getObjValAs? Bool "nativeArgs").toOption.getD false
    let rows ← IO.ofExcept <| item.getObjValAs? (Array Json) "entries"
    for row in rows do
      let op ← IO.ofExcept <| row.getObjValAs? String "opId"
      let symbol ← IO.ofExcept <| row.getObjValAs? String "symbol"
      -- Some entries in the original registry bind the same symbol twice.
      let name := if rows.size == 1 then (item.getObjValAs? String "artifact").toOption else
        rows.findSome? fun candidate =>
          if (candidate.getObjValAs? String "symbol").toOption == some symbol then
            (candidate.getObjValAs? String "standalone").toOption
          else none
      if let some stem := name then
        let aliases := (row.getObjValAs? (Array String) "aliases").toOption.getD #[]
        let binding := (row.getObjValAs? String "decl").toOption.getD (stem.decapitalize ++ "Art")
        for id in aliases.push op do
          out := out.push {
            op := id
            native
            symbol
            name := catalogNamespace ++ (stem ++ "Text").toName
            artifact := catalogNamespace ++ binding.toName }
  return out

private def roots : IO (Array Root) := do
  let data ← IO.ofExcept <| Json.parse (← IO.FS.readFile catalogPath)
  let proofs ← IO.ofExcept (data.getObjVal? "proofs")
  let mut out := #[]
  for sectionName in ["shared", "additional"] do
    let group ← IO.ofExcept (proofs.getObjVal? sectionName)
    let entries ← IO.ofExcept group.getObj?
    for (op, spec) in entries do
      let (key, bindings, tapeModel) ←
        if let .ok model := spec.getObjValAs? String "tapeModel" then
          pure ("agreement", #[], some (catalogNamespace ++ model.toName))
        else
          pure ("certificate", ← IO.ofExcept (spec.getObjValAs? (Array String) "bindings"), none)
      let cert ← IO.ofExcept (spec.getObjValAs? String key)
      let root : Root := {id := op, bindings, tapeModel, theoremName := catalogNamespace ++ cert.toName}
      out := out.push root
      if let .ok law := spec.getObjValAs? String "distribution" then
        out := out.push {root with equation := true, theoremName := catalogNamespace ++ law.toName}
      else if tapeModel.isSome then
        throw (IO.userError s!"missing tape distribution for {op}")
      if tapeModel.isSome then
        let program ← IO.ofExcept (spec.getObjVal? "reference")
        let entries ← IO.ofExcept (program.getObjValAs? (Array String) "entries")
        let base ← IO.ofExcept (program.getObjValAs? Nat "base")
        let digits ← IO.ofExcept (program.getObjValAs? Nat "digits")
        let variants ← match program.getObjVal? "variants" with
          | .ok v => IO.ofExcept (fromJson? (α := Array Variant) v)
          | .error _ => pure #[]
        let circuit := catalogNamespace ++ (cert.dropEnd "_correct".length).toString.toName
        for (label, equation) in [("execution", false), ("readbackLaw", true)] do
          let thm ← IO.ofExcept (program.getObjValAs? String label)
          if !equation then
            let controller := (catalogNamespace ++ thm.toName).getPrefix
            out := out.push { root with
              bindings := entries
              archivedProfile := some (base, digits)
              theoremName := controller ++ `archived }
          out := out.push { root with
            bindings := entries
            variants
            controllerCircuit := some circuit
            equation := equation
            theoremName := catalogNamespace ++ thm.toName }
  if out.isEmpty then throw (IO.userError "empty CUDA catalog")
  return out

private def conclusion : Expr → Expr
  | .forallE _ _ body _ => conclusion body
  | .mdata _ e => conclusion e
  | e => e

/-- Follow the implementation definitions named by a theorem statement.
An image mentioned only by a hypothesis or proof body does not count. -/
private def usedImages (env origin : Environment) (implementation : Expr)
    (decoded : Bool := false) : NameSet := Id.run do
  let mut todo := implementation.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut out : NameSet := {}
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    -- Replayed constants have no module index in the kernel environment.
    -- Get only the module label from the original import, and read the body from env.
    let some m := moduleOf? origin n | continue
    if !catalogModule.isPrefixOf m then continue
    let some (.defnInfo info) := env.find? n | continue
    let found := if decoded then
        compiledNamespace.isPrefixOf n && info.type.isConstOf `Lachesis.Front.KDecoded
      else (catalogModule ++ `Artifacts).isPrefixOf m && info.type.isConstOf ``String
    if found then
      out := out.insert n
    else
      todo := info.value.getUsedConstants.toList ++ todo
  return out

private def checkArtifact (env : Environment) (image : Image) : IO Unit := do
  let payload := mkApp (mkConst ``String.toUTF8) (mkConst image.name)
  let expected := mkApp2 (mkConst `SigabaNeo.Hardware.Artifact.mk) (mkStrLit image.symbol) payload
  unless (Kernel.isDefEq env {} (mkConst image.artifact) expected).toOption == some true do
    throw (IO.userError s!"{image.artifact} must contain {image.symbol} and {image.name}")

/-- The native sampling entries are device programs, including any reachable
helpers. Check the same literal, symbol, artifact and decoded body as the proof. -/
private def checkSamplerEntry (env : Environment) (op : String) : IO Unit := do
  let text := String.join ((op.splitOn "_").map String.capitalize) ++ "Text"
  let name := compiledNamespace ++ text.toName
  let some (.lit (.strVal body)) := (env.find? name).bind (·.value?)
    | throw (IO.userError s!"expected PTX literal {name}")
  let marker := ".visible .entry "
  let [line] := (body.splitOn "\n").filter (·.startsWith marker)
    | throw (IO.userError s!"expected one entry in {name}")
  let symbol := ((line.drop marker.length).takeWhile (· != '(')).toString
  let data ← if ["raw_matrix_mul", "ntt_forward", "ntt_inverse"].contains op then do
      let module ← IO.FS.readFile (samplerDir / "cuda/generated/mp12.ptx")
      pure (← IO.ofExcept (SigabaNeo.Hardware.isolateEntry module symbol)).toUTF8
    else IO.FS.readBinFile (samplerDir / "Compiled/Reference" / (op ++ ".ptx"))
  unless body.toUTF8 == data do throw (IO.userError s!"stale sampler image {name}")
  let artifact := compiledNamespace ++ (op ++ "Art").toName
  checkArtifact env {op, name, symbol, artifact, native := true}
  let dec := compiledNamespace ++ (op ++ "_ptx_decoded").toName
  let some (.thmInfo th) := env.find? dec | throw (IO.userError s!"missing {dec}")
  let some (_, lhs, rhs) := th.type.eq? | throw (IO.userError s!"expected decoding equation {dec}")
  let kernel := compiledNamespace ++ (op ++ "_kernel").toName
  unless lhs == mkApp (mkConst `SigabaNeo.Hardware.PTX.decodeEntry) (mkConst artifact) &&
      rhs.isAppOfArity `Option.some 2 && rhs.appArg!.isConstOf kernel do
    throw (IO.userError s!"{dec} must decode {artifact} to {kernel}")

private def checkController (env origin : Environment) (root : Root) (circuit : Name)
    (ty : Expr) : IO Unit := do
  let n := root.theoremName
  let body := conclusion ty
  let deps := body.getUsedConstants
  let predicate := n.getPrefix ++ `Executes
  let expected := if root.equation then `Eq else predicate
  unless body.isAppOf expected && deps.contains circuit do
    throw (IO.userError s!"{n} must relate {expected} to {circuit}")
  if root.equation then
    let (model, readback) := if circuit == catalogNamespace ++ `Trapdoor.trapdoorSample then
        (`Trapdoor.Layout.trapGen, `Trapdoor.readKeyOutput)
      else (`Trapdoor.Layout.output, `Trapdoor.Gates.readOutputBits)
    for k in [`PMF.map, `SigabaNeo.Hardware.uniformCoinBytes, `SigabaNeo.Fixed.Circuit.law,
        catalogNamespace ++ model, catalogNamespace ++ readback] do
      unless deps.contains k do throw (IO.userError s!"{n} is missing {k}")
  else
    unless deps.contains `SigabaNeo.Fixed.Circuit.run do
      throw (IO.userError s!"{n} is missing the circuit run")
    let stems := root.bindings ++ root.variants.map (·.stem)
    let expected : NameSet := .ofList (stems.toList.map fun s =>
      compiledNamespace ++ (s ++ "_kernel").toName)
    let actual := usedImages env origin (mkConst predicate) true
    unless !expected.isEmpty && actual.toList == expected.toList do
      throw (IO.userError s!"{predicate} uses {actual.toList}, expected {expected.toList}")
    for op in root.bindings do checkSamplerEntry env op
    for v in root.variants do
      unless root.bindings.contains v.entry do throw (IO.userError s!"unexpected entry {v.entry}")
      checkSamplerEntry env v.stem

/-- For an implementation with one entry the kernel can reduce the
image projection directly, including mode-dependent dispatch. -/
private def checkImage (env : Environment) (implementation artifact : Name) : IO Unit := do
  let some (.defnInfo info) := env.find? implementation
    | throw (IO.userError s!"missing implementation {implementation}")
  let good ← runCore env <| Meta.MetaM.run' do
    Meta.forallTelescope info.type fun xs _ => do
      let p := mkAppN (mkConst implementation) xs
      let selected := mkProj `SigabaNeo.Hardware.Kernel 0 p
      match Kernel.isDefEq env (← getLCtx) selected (mkConst artifact) with
      | .ok yes => return yes
      | .error _ => return false
  unless good do throw (IO.userError s!"{implementation} does not select {artifact}")

private def validate (env origin : Environment) (root : Root) (images : Array Image) : IO Unit := do
  let n := root.theoremName
  let some (.thmInfo val) := env.find? n | throw (IO.userError s!"missing theorem {n}")
  if let some (base, digits) := root.archivedProfile then
    -- Check the order as well as the set of artifacts. This also makes the
    -- kernel replay check the default build's selection proof and its axioms.
    let args := root.bindings.map fun op => mkConst (compiledNamespace ++ (op ++ "Art").toName)
    let expected := mkAppN (mkConst (n.getPrefix ++ `Decoded))
      (#[mkNatLit base, mkNatLit digits] ++ args)
    unless (Kernel.isDefEq env {} val.type expected).toOption == some true do
      throw (IO.userError s!"{n} does not certify the registered {base}/{digits} build")
    return
  if let some circuit := root.controllerCircuit then
    return ← checkController env origin root circuit val.type
  let head := (conclusion val.type).getAppFn.constName?
  let allowed :=
    if root.equation then [`Eq]
    else if root.tapeModel.isSome then [`SigabaNeo.Hardware.Agreement, `Eq]
    else [`SigabaNeo.Hardware.Kernel.Correct, `SigabaNeo.Hardware.Kernel.NativeCorrect,
      `SigabaNeo.Hardware.Controller.Correct]
  unless head.any allowed.contains do
    throw (IO.userError s!"{n} has an unexpected conclusion {head}")

  if root.bindings.isEmpty && root.tapeModel.isNone then
    unless root.id == "Projection" do
      throw (IO.userError s!"empty bindings for {n}")
    return
  unless (moduleOf? origin n).any catalogModule.isPrefixOf do
    throw (IO.userError s!"{n} is defined outside {catalogModule}")
  let suffix := if root.equation then "_distribution" else "_correct"
  let stem := (n.toString.dropEnd suffix.length).toString
  let implementation := root.tapeModel.getD (stem ++ "GPU").toName
  let circuit := stem.toName
  let deps := (conclusion val.type).getUsedConstants
  for expected in [implementation, circuit] do
    unless deps.contains expected do throw (IO.userError s!"{n} is missing {expected}")
  if root.equation then
    for expected in [`PMF.map, `SigabaNeo.Hardware.uniformCoinBytes, `SigabaNeo.Fixed.Circuit.law] do
      unless deps.contains expected do throw (IO.userError s!"{n} is missing {expected}")
  if root.tapeModel.isSome then
    -- The generated-key restriction of SamplePre is a binder on the
    -- per-tape equation. Require both sides in its conclusion.
    if !root.equation && head == some `Eq then
      for expected in [`SigabaNeo.Hardware.tapeBytes, `SigabaNeo.Fixed.Circuit.run] do
        unless deps.contains expected do throw (IO.userError s!"{n} is missing {expected}")
    return
  let native := head == some `SigabaNeo.Hardware.Kernel.NativeCorrect
  let mut expected : NameSet := {}
  let mut artifacts : NameSet := {}
  for op in root.bindings do
    let candidates := images.filter (fun i => i.op == op && i.native == native)
    if candidates.isEmpty then throw (IO.userError s!"no image for {op} in {n}")
    for image in candidates do
      expected := expected.insert image.name
      artifacts := artifacts.insert image.artifact
  if !root.equation && head != some `SigabaNeo.Hardware.Controller.Correct then
    if let [artifact] := artifacts.toList then
      checkImage env implementation artifact
      return
  -- Multi-launch controllers, word-width specializations and laws.
  let actual := usedImages env origin (mkConst implementation)
  unless actual.toList == expected.toList do
    throw (IO.userError s!"{n} uses {actual.toList}, expected {expected.toList}")

def run : IO Unit := do
  let mod := catalogModule
  let targets := (← roots) ++ projections
  let entries ← readImages
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod}] {} (loadExts := false)
  -- Keep the model, decoder and floating-point formats in the optional GPU replay.
  let replay := env.header.moduleNames.filter fun m =>
    [`SigabaNeoStd, `SigabaNeoDSL, `SigabaNeoLatex, `Model, `Front, `FloatLib].contains m.getRoot ||
    m == `SigabaNeo.Standings || m.getRoot == mod.getRoot
  for image in entries do checkArtifact env image
  for root in targets do
    validate env env root entries
    unless (moduleOf? env root.theoremName).any replay.contains do
      throw (IO.userError s!"{root.theoremName} is outside the replay closure")
  IO.println s!"Replaying {replay.size} modules from {mod} for {targets.size} theorems"
  (← IO.getStdout).flush
  let checked ← replayModules env replay
  for image in entries do checkArtifact checked image
  for root in targets do
    validate checked env root entries
    let axs ← proofAxioms checked root.theoremName
    for ax in axs do
      unless standardAxioms.contains ax do
        throw (IO.userError s!"{root.theoremName} depends on {ax}")
    IO.println s!"PASS {root.id} {root.theoremName} {axs}"
  IO.println s!"Replayed {targets.size} theorems using only the standard axioms"

/-- Match independently extracted entry bytes to the declarations seen by the kernel.
This catches stale builds after a change to an included file. -/
def images (dir : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := catalogModule}] {} (loadExts := false)
  let entries ← readImages
  for image in entries do checkArtifact env image
  for root in (← roots) ++ projections do validate env env root entries
  let expected : NameSet := .ofList (entries.toList.map (·.name))
  let mut seen : NameSet := {}
  for item in ← dir.readDir do
    if !item.fileName.endsWith "Text.ptx" then continue
    let id := catalogNamespace ++ (item.fileName.dropEnd 4).toString.toName
    let some info := env.find? id | throw (IO.userError s!"missing PTX literal {id}")
    let some (.lit (.strVal body)) := info.value? | throw (IO.userError s!"expected literal {id}")
    unless body.toUTF8 == (← IO.FS.readBinFile item.path) do
      throw (IO.userError s!"PTX mismatch for {id}")
    seen := seen.insert id
  unless !seen.isEmpty && seen.toList == expected.toList do
    throw (IO.userError s!"PTX image set mismatch, found {seen.toList}, expected {expected.toList}")
  IO.println s!"Matched {seen.toList.length} compiled Lean PTX literals in {catalogModule}"

end GPUReplay

open GPUReplay

def main (args : List String) : IO Unit := do
  match args with
  | [] => run
  | ["--images", dir] => images dir
  | _ => throw (IO.userError "usage: lake env lean --run tests/GPU.lean [--images DIR]")
