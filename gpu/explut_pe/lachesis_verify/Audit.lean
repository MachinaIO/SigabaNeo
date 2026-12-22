import ExpLUT
import PE.ExpLUT.Practical.IR.Trace
import PE.ExpLUT.Practical.IR.Refine
import Lean

/-! Check the complete library, including private lemmas, auxiliary
declarations, and modules without explicit per-theorem print commands. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut expected : NameSet := {}
  expected := expected.insert `ExpLUT
  for entry in ← System.FilePath.readDir "ExpLUT" do
    if entry.path.extension == some "lean" then
      expected := expected.insert (`ExpLUT ++ (entry.path.fileStem.getD "").toName)
  let imports := env.allImportedModuleNames
  let mut shared : Nat := 0
  for mod in imports do
    if (`PE.ExpLUT.Practical.IR).isPrefixOf mod then
      expected := expected.insert mod
      shared := shared + 1
  if shared == 0 then throwError "Missing shared IR"
  for mod in expected do
    unless imports.contains mod do throwError "Missing import {mod}"
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := imports[idx.toNat]!
    unless (`ExpLUT).isPrefixOf mod || (`PE.ExpLUT.Practical.IR).isPrefixOf mod do continue
    unless expected.contains mod do throwError "Unexpected module {mod}"
    decls := decls + 1
    if info.isTheorem then thms := thms + 1
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "Unexpected dependency {ax} in {name} from {mod}"
  logInfo m!"PASS {expected.toList.length} modules ({shared} shared IR), {decls} constants, {thms} theorem declarations"
