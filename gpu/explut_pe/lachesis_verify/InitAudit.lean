import ExpLUT.InitSafe
import Lean

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut names : NameSet := {}
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  for (name,info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.allImportedModuleNames[idx.toNat]!
    unless mod.toString.startsWith "ExpLUT.Init" do continue
    names := names.insert mod
    decls := decls + 1
    if info.isTheorem then thms := thms + 1
    for ax in ← collectAxioms name do
      unless #[`propext,`Quot.sound,`Classical.choice].contains ax do
        throwError "Unexpected axiom {ax} in {name} from {mod}"
  unless names.toList.length = 61 do throwError "Incomplete import set {names.toList}"
  logInfo m!"PASS {names.toList.length} modules, {decls} constants, {thms} theorem declarations"

#print axioms ExpLUT.dense_setup
#print axioms ExpLUT.dense_companion
#print axioms ExpLUT.dense_enc
#print axioms ExpLUT.dense_keyGen
#print axioms ExpLUT.dense_init_numeric
#print axioms ExpLUT.dense_setup_stage
#print axioms ExpLUT.dense_enc_stage
#print axioms ExpLUT.InitPTX.Verify.Arithmetic.eval_ok
#print axioms ExpLUT.InitPTX.Verify.Launch.numeric_eq
#print axioms ExpLUT.InitPTX.Verify.Launch.Complete.primary
#print axioms ExpLUT.dense_setup_steps
#print axioms ExpLUT.dense_enc_steps
#print axioms ExpLUT.dense_init_steps
#print axioms ExpLUT.InitPTX.Verify.Prefix.close
