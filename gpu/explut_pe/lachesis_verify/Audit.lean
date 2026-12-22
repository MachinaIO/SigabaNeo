import ExpLUT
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
  for mod in expected do
    unless imports.contains mod do throwError "Missing import {mod}"
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := imports[idx.toNat]!
    unless (`ExpLUT).isPrefixOf mod do continue
    unless expected.contains mod do throwError "Unexpected module {mod}"
    decls := decls + 1
    if info.isTheorem then thms := thms + 1
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "Unexpected dependency {ax} in {name} from {mod}"
  logInfo m!"PASS {expected.toList.length} modules, {decls} constants, {thms} theorem declarations"
