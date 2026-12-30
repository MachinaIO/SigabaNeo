import SigabaNeo.Trusted.Check

/-! Check the standard CUDA catalog from the root package and the ExpLUT
catalog with `--explut` under AdvancedCryptography. Neither mode uses a
submission or an approved problem. -/

open Lean SigabaNeo.Check

namespace GPUReplay

structure Root where
  id : String
  theoremName : Name
  equation : Bool := false
  bindings : Array String := #[]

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

private def expLut : Array Root :=
  let samplers := #[`Trapdoor.trapdoorSample_law, `Trapdoor.readback_law,
    `Preimage.preimageSample_circuit_law]
  let bridge := #[`preimageSample_law, `preimageCircuit_law, `trapdoorSample_law]
  let all := (samplers.map fun n => `AdvancedCryptography.ExpLUT.GPU ++ n) ++
    (bridge.map fun n => `AdvancedCryptography.ExpLUT.Dim.GPU ++ n)
  all.map fun n => {id := "ExpLUT", theoremName := n, equation := true}

/-- Each package owns its CUDA catalog and imports only its own entry point. -/
structure Suite where
  mod : Name
  ns : Name
  catalog : String
  extra : Array Root

def std : Suite :=
  ⟨`SigabaNeoStd.Lattices.GPU, `SigabaNeo.Lattices.GPU,
    "SigabaNeoStd/Lattices/GPU/cuda/mxx.json", projections⟩

def app : Suite :=
  ⟨`PE.ExpLUT.GPU, `AdvancedCryptography.ExpLUT.GPU, "PE/ExpLUT/GPU/cuda/mxx.json", expLut⟩

private def readImages (suite : Suite) : IO (Array Image) := do
  let data ← IO.ofExcept <| Json.parse (← IO.FS.readFile suite.catalog)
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
            name := suite.ns ++ (stem ++ "Text").toName
            artifact := suite.ns ++ binding.toName }
  return out

private def roots (suite : Suite) : IO (Array Root) := do
  let data ← IO.ofExcept <| Json.parse (← IO.FS.readFile suite.catalog)
  let proofs ← IO.ofExcept (data.getObjVal? "proofs")
  let mut out := #[]
  for sectionName in ["shared", "additional"] do
    let group ← IO.ofExcept (proofs.getObjVal? sectionName)
    let entries ← IO.ofExcept group.getObj?
    for (op, spec) in entries do
      let cert ← IO.ofExcept (spec.getObjValAs? String "certificate")
      let bindings ← IO.ofExcept <| spec.getObjValAs? (Array String) "bindings"
      out := out.push {id := op, bindings, theoremName := suite.ns ++ cert.toName}
      if let .ok law := spec.getObjValAs? String "distribution" then
        out := out.push { id := op, bindings, equation := true,
                          theoremName := suite.ns ++ law.toName }
  if out.isEmpty then throw (IO.userError "empty CUDA catalog")
  return out

private def conclusion : Expr → Expr
  | .forallE _ _ body _ => conclusion body
  | .mdata _ e => conclusion e
  | e => e

/-- Follow the implementation definitions named by a theorem statement.
An image mentioned only by a hypothesis or proof body does not count. -/
private def usedImages (suite : Suite) (env origin : Environment) (implementation : Expr) : NameSet := Id.run do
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
    if !suite.mod.isPrefixOf m && !std.mod.isPrefixOf m then continue
    let some (.defnInfo info) := env.find? n | continue
    if ((suite.mod ++ `Artifacts).isPrefixOf m || (std.mod ++ `Artifacts).isPrefixOf m) &&
        info.type.isConstOf ``String then
      out := out.insert n
    else
      todo := info.value.getUsedConstants.toList ++ todo
  return out

private def checkArtifact (env : Environment) (image : Image) : IO Unit := do
  let payload := mkApp (mkConst ``String.toUTF8) (mkConst image.name)
  let expected := mkApp2 (mkConst `SigabaNeo.Hardware.Artifact.mk) (mkStrLit image.symbol) payload
  unless (Kernel.isDefEq env {} (mkConst image.artifact) expected).toOption == some true do
    throw (IO.userError s!"{image.artifact} must contain {image.symbol} and {image.name}")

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

private def validate (suite : Suite) (env origin : Environment) (root : Root) (images : Array Image) : IO Unit := do
  let n := root.theoremName
  let some (.thmInfo val) := env.find? n | throw (IO.userError s!"missing theorem {n}")
  let head := (conclusion val.type).getAppFn.constName?
  let allowed := if root.equation then [`Eq] else
    [`SigabaNeo.Hardware.Kernel.Correct, `SigabaNeo.Hardware.Kernel.NativeCorrect,
     `SigabaNeo.Hardware.Controller.Correct]
  unless head.any allowed.contains do
    throw (IO.userError s!"{n} has an unexpected conclusion {head}")

  if root.bindings.isEmpty then
    unless root.id == "ExpLUT" || root.id == "Projection" do
      throw (IO.userError s!"empty bindings for {n}")
    return
  unless (moduleOf? origin n).any suite.mod.isPrefixOf do
    throw (IO.userError s!"{n} is defined outside {suite.mod}")
  let suffix := if root.equation then "_distribution" else "_correct"
  let stem := (n.toString.dropEnd suffix.length).toString
  let implementation := (stem ++ "GPU").toName
  let circuit := if root.id == "explut.coin_tile" then
      `SigabaNeo.Lattices.GPU.WordOps.uniformIntervalSample
    else stem.toName
  let deps := (conclusion val.type).getUsedConstants
  for expected in [implementation, circuit] do
    unless deps.contains expected do throw (IO.userError s!"{n} is missing {expected}")
  if root.equation then
    for expected in [`PMF.map, `SigabaNeo.Hardware.uniformCoinBytes, `SigabaNeo.Fixed.Circuit.law] do
      unless deps.contains expected do throw (IO.userError s!"{n} is missing {expected}")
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
  let actual := usedImages suite env origin (mkConst implementation)
  unless actual.toList == expected.toList do
    throw (IO.userError s!"{n} uses {actual.toList}, expected {expected.toList}")

def run (suite : Suite) : IO Unit := do
  let mod := suite.mod
  let targets := (← roots suite) ++ suite.extra
  let entries ← readImages suite
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod}] {} (loadExts := false)
  let replay := env.header.moduleNames.filter fun m =>
    [`SigabaNeoStd, `SigabaNeoDSL, `SigabaNeoLatex].contains m.getRoot ||
    m == `SigabaNeo.Standings || m.getRoot == mod.getRoot
  for image in entries do checkArtifact env image
  for root in targets do
    validate suite env env root entries
    unless (moduleOf? env root.theoremName).any replay.contains do
      throw (IO.userError s!"{root.theoremName} is outside the replay closure")
  IO.println s!"Replaying {replay.size} modules from {mod} for {targets.size} theorems"
  (← IO.getStdout).flush
  let checked ← replayModules env replay
  for image in entries do checkArtifact checked image
  for root in targets do
    validate suite checked env root entries
    let axs ← proofAxioms checked root.theoremName
    for ax in axs do
      unless standardAxioms.contains ax do
        throw (IO.userError s!"{root.theoremName} depends on {ax}")
    IO.println s!"PASS {root.id} {root.theoremName} {axs}"
  IO.println s!"Replayed {targets.size} theorems using only the standard axioms"

/-- Match independently extracted entry bytes to the declarations seen by the kernel.
This catches stale builds after a change to an included file. -/
def images (suite : Suite) (dir : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := suite.mod}] {} (loadExts := false)
  let entries ← readImages suite
  for image in entries do checkArtifact env image
  for root in (← roots suite) ++ suite.extra do validate suite env env root entries
  let expected : NameSet := .ofList (entries.toList.map (·.name))
  let mut seen : NameSet := {}
  for item in ← dir.readDir do
    if !item.fileName.endsWith "Text.ptx" then continue
    let id := suite.ns ++ (item.fileName.dropEnd 4).toString.toName
    let some info := env.find? id | throw (IO.userError s!"missing PTX literal {id}")
    let some (.lit (.strVal body)) := info.value? | throw (IO.userError s!"expected literal {id}")
    unless body.toUTF8 == (← IO.FS.readBinFile item.path) do
      throw (IO.userError s!"PTX mismatch for {id}")
    seen := seen.insert id
  unless !seen.isEmpty && seen.toList == expected.toList do
    throw (IO.userError s!"PTX image set mismatch, found {seen.toList}, expected {expected.toList}")
  IO.println s!"Matched {seen.toList.length} compiled Lean PTX literals in {suite.mod}"

end GPUReplay

open GPUReplay

def main (args : List String) : IO Unit := do
  let (suite, rest) := match args with
    | "--explut" :: rest => (app, rest)
    | _ => (std, args)
  match rest with
  | [] => run suite
  | ["--images", dir] => images suite dir
  | _ => throw (IO.userError "usage: lake env lean --run tests/GPU.lean [--explut] [--images DIR]")
