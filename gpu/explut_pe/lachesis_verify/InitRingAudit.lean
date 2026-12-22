import ExpLUT.InitRingCiphertext
import ExpLUT.InitRingExact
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
    unless mod.toString.startsWith "ExpLUT.InitRing" do continue
    names := names.insert mod
    decls := decls + 1
    if info.isTheorem then thms := thms + 1
    for ax in ← collectAxioms name do
      unless #[`propext,`Quot.sound,`Classical.choice].contains ax do
        throwError "Unexpected axiom {ax} in {name} from {mod}"
  unless names.toList.length = 42 do throwError "Incomplete import set {names.toList}"
  logInfo m!"PASS {names.toList.length} modules, {decls} constants, {thms} theorem declarations"

#print axioms ExpLUT.InitPTX.Ring.graph_ok
#print axioms ExpLUT.InitPTX.Ring.compare_ok
#print axioms ExpLUT.InitPTX.Ring.Fourier.convolution
#print axioms ExpLUT.InitPTX.Ring.Fourier.automorphism
#print axioms ExpLUT.InitPTX.Ring.Fourier.project
#print axioms ExpLUT.InitPTX.Ring.whole_setup
#print axioms ExpLUT.InitPTX.Ring.whole_to_finite
#print axioms ExpLUT.InitPTX.Ring.whole_grid
#print axioms ExpLUT.InitPTX.Ring.Carry.encryption
#print axioms ExpLUT.InitPTX.Ring.Fixtures.valid
#print axioms ExpLUT.InitPTX.Ring.Fixtures.crt
#print axioms ExpLUT.InitPTX.Ring.Fixtures.root_init
#print axioms ExpLUT.InitPTX.Ring.Fixtures.inverse_init
#print axioms ExpLUT.InitPTX.Ring.Fixtures.host_match
#print axioms ExpLUT.InitPTX.Ring.Fixtures.exact_dc
#print axioms ExpLUT.InitPTX.Ring.Fixtures.setup_entry
#print axioms ExpLUT.InitPTX.Ring.Fixtures.entry
#print axioms ExpLUT.InitPTX.Ring.Fixtures.enc_pair
#print axioms ExpLUT.InitPTX.Ring.Fixtures.key_entry
#print axioms ExpLUT.InitPTX.Ring.Fixtures.reconstructed
#print axioms ExpLUT.InitPTX.Ring.Fixtures.finite_entry
#print axioms ExpLUT.InitPTX.Ring.Fixtures.enc_final
#print axioms ExpLUT.InitPTX.Ring.Carry.expand
#print axioms ExpLUT.InitPTX.Ring.Fixtures.ciphertext
#print axioms ExpLUT.InitPTX.Ring.Fixtures.Host.header
#print axioms ExpLUT.InitPTX.Ring.Fixtures.Host.weight_pair
#print axioms ExpLUT.InitPTX.Ring.Fixtures.Host.setup_bytes
#print axioms ExpLUT.InitPTX.Ring.Fixtures.weighted_mod
#print axioms ExpLUT.InitPTX.Ring.Fixtures.dc_mod
#print axioms ExpLUT.InitPTX.Ring.Fixtures.digit_mod
#print axioms ExpLUT.InitPTX.Ring.Fixtures.Exact.key
#print axioms ExpLUT.InitPTX.Ring.Fixtures.finite_key
