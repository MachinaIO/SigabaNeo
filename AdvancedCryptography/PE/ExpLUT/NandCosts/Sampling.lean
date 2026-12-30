import PE.ExpLUT.NandCosts.Calls
import PE.ExpLUT.RunSetup

/-! Gate counts of the two algorithms without variable-length input parsers. -/

namespace AdvancedCryptography.ExpLUT.Arch.NAND
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open Direct.Compiler

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem simNode (g : Implementation) (k : ℕ) (e : WiringEnv) :
    nodeWork g k library simBody e = simCost k e := by
  simp only [simBody, nodeWork, nodesWork, List.map_cons, List.map_nil, Size.eval,
    work_SampleU, work_Unpack, work_Frame, Block.sampleU_work, simCost, Nat.add_assoc, Nat.add_zero]

private theorem setupNode (g : Implementation) (k : ℕ) (e : WiringEnv) (hk : 0 < e "K") :
    nodeWork g k library setupBody e = setupCost k e (e "K" - 1) := by
  simp only [setupBody, nodeWork, nodesWork, List.map_cons, List.map_nil, Size.eval,
    work_SampleU, work_SampleBit, work_MonoMul, work_ScaleG, work_VecMat, work_RSub,
    work_Unpack, work_Frame, Block.sampleU_work, Block.monomial_work _ hk, Block.scaleG_work _ _ hk,
    Block.vecMat_work _ _ _ hk, Block.ringSub_work _ hk, setupCost, Nat.add_assoc,
    Nat.add_zero, Nat.zero_add]

theorem sim_work (s k : ℕ) :
    (standard (explutCircuit s) k "Sim").work = simCost k (envG s k) :=
  (standard_work _ _ _ (algorithm?_sim s)).trans (simNode _ k (envG s k))

theorem setup_work (s k : ℕ) :
    (standard (explutCircuit s) k "setup").work =
      setupCost k (envG s k) (envG s k "K" - 1) :=
  (standard_work _ _ _ (algorithm?_setup s)).trans (setupNode _ k (envG s k) (positive_k s k))

end AdvancedCryptography.ExpLUT.Arch.NAND
