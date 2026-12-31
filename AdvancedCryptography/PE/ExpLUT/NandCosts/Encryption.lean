import PE.ExpLUT.NandCosts.Sizes
import PE.ExpLUT.RunEncBody

/-! Exact cost of the encryption circuit, including all three loops. -/

namespace AdvancedCryptography.ExpLUT.Arch.NAND
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open Direct.Compiler

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
open EncRun

private theorem encNode (g : Implementation) (k : ℕ) (e : WiringEnv) (h : Sizes k e) :
    nodeWork g k library encBody e = encCost k e (e "K" - 1) := by
  have h1 := h.encFields (j := 1) (m := e "Lmpk") (by decide) (by decide) (.inl rfl)
  have h2 := h.encFields (j := 2) (m := e "Lx") (by decide) (by decide) (.inr (.inl rfl))
  have h3 := h.encFields (j := 3) (m := 1) (by decide) (by decide) (.inr (.inr rfl))
  have hk := h.positive
  simp only [encBody, encHead, encSamp, encPre, encL1, encL2, encL3, encTail, encEnd,
    List.cons_append, List.nil_append, nodeWork, nodesWork, List.map_cons, List.map_nil,
    Size.eval, bindVar, String.reduceEq, ite_true, ite_false,
    work_Field, work_Pack, work_MonoMul, work_SampleCBD, work_SampleFlood, work_VecMat,
    work_RAdd, work_Aut, work_ScaleG, work_RSub, work_GInvT, work_EncBit, work_Unpack,
    work_Frame, h1, h2, h3, Block.monomial_work _ hk, h.eta, Block.sampleCBD_work _ hk,
    show 5 + Nat.log2 16 * 9 = 41 by decide, show Nat.log2 16 + 1 = 5 by decide,
    Block.sampleFlood_work, Block.vecMat_work _ _ _ hk, Block.ringAdd_work _ hk,
    Block.automorphism_work _ _ hk, Block.scaleG_work _ _ hk, Block.ringSub_work _ hk,
    Block.digits_work, rounds_const, encCost, Nat.add_assoc, Nat.add_zero, Nat.zero_add]

theorem enc_work {s k : ℕ} (hs : 0 < s) (hk : 0 < k) :
    (standard (explutCircuit s) k "enc").work =
      encCost k (envG s k) (envG s k "K" - 1) := by
  obtain ⟨a, ha, _, _, hb⟩ := algorithm?_enc s
  refine (standard_work _ _ _ ha).trans ?_
  exact (congrArg (fun b => nodeWork (explutCircuit s) k library b (envG s k)) hb).trans
    (encNode _ _ _ (sizes hs hk))

end AdvancedCryptography.ExpLUT.Arch.NAND
