import PE.ExpLUT.NandCosts.Sizes
import PE.ExpLUT.RunStepBody

/-!
# NAND counts of the table-dependent algorithms

The body lemmas use an arbitrary size environment satisfying the public size laws.
In the inner loops, the step-dependent rotation amounts only affect routing.
Each binary tree of rotations therefore costs exactly (2^b - 1) times its body.
-/

namespace AdvancedCryptography.ExpLUT.Arch.NAND
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open Direct.Compiler

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem flag_width (s : ℕ) (name : String) (i : Index)
    (h : name = "vok" ∨ name = "bok" ∨ name = "tok" ∨ name = "fok") :
    width (explutCircuit s) ⟨name, i⟩ = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

private theorem klo_width (s : ℕ) (i : Index) : width (explutCircuit s) ⟨"klo", i⟩ = "Wl" := rfl
private theorem probe_one : (probe 1).work = 0 := rfl

private theorem keyNode (s k : ℕ) (e : WiringEnv) (h : Sizes k e) :
    nodeWork (explutCircuit s) k library (.seq (keyHead ++ keyMid ++ keyEnd)) e =
      keyCost k e (e "K" - 1) (k - 1) (e "W" - 1) := by
  have h1 := h.keyFields (j := 1) (m := e "Lmsk") 1 (by decide) (by decide) (.inl rfl)
  have h2 := h.keyFields (j := 2) (m := e "Lt") 0 (by decide) (by decide) (.inr rfl)
  have hk := h.positive
  simp only [keyHead, keyMid, keyEnd, List.cons_append, List.nil_append,
    nodeWork, nodesWork, List.map_cons, List.map_nil, Size.eval, bindVar,
    String.reduceEq, ite_true, ite_false, Bool.false_eq_true, decide_true, Nat.reduceEqDiff, decide_false,
    flag_width s "vok" _ (.inl rfl), flag_width s "bok" _ (.inr (.inl rfl)),
    flag_width s "tok" _ (.inr (.inr (.inl rfl))), flag_width s "fok" _ (.inr (.inr (.inr rfl))),
    klo_width, probe_one, Block.mux_work,
    work_Field, work_Pack, work_TableParse, work_MonoMul, work_ScaleG, work_GInvT,
    work_MatMulT, work_LutCoefs, work_Aut, work_RAdd, work_SampleBox, work_VecMat,
    work_RotBlocks, work_RSub, work_GDec, work_InBox, work_Mask, work_Unpack, work_Frame,
    work_Const, h1, h2, h.table, Block.monomial_work _ hk, Block.scaleG_work _ _ hk,
    Block.digits_work, Block.matMulT_work _ _ _ _ hk, Block.lutCoefs_work _ hk,
    Block.automorphism_work _ _ hk, Block.ringAdd_work _ hk, Block.sampleBox_work _ hk,
    Block.vecMat_work _ _ _ hk, Block.ringSub_work _ hk, Block.inBox_work _ hk h.box,
    Block.mask_work, rounds_const, rounds_geometric, h.width, keyCost, stepCost,
    Nat.add_assoc, Nat.add_zero, Nat.zero_add, one_mul]

private theorem decNode (s k : ℕ) (e : WiringEnv) (h : Sizes k e) :
    nodeWork (explutCircuit s) k library (.seq (decHead ++ decMid ++ decEnd)) e =
      decCost k e (e "K" - 1) (k - 1) (e "W" - 1) := by
  have h1 := h.decFields (j := 1) (m := e "Lsk") 1 (by decide) (by decide) (.inl rfl)
  have h2 := h.decFields (j := 2) (m := e "Lt") 0 (by decide) (by decide) (.inr (.inl rfl))
  have h3 := h.decFields (j := 3) (m := e "Lct") 1 (by decide) (by decide) (.inr (.inr rfl))
  have hk := h.positive
  simp only [decHead, decMid, decEnd, List.cons_append, List.nil_append,
    nodeWork, nodesWork, List.map_cons, List.map_nil, Size.eval, bindVar,
    String.reduceEq, ite_true, ite_false, decide_true, Nat.reduceEqDiff, decide_false,
    flag_width s "vok" _ (.inl rfl), flag_width s "tok" _ (.inr (.inr (.inl rfl))),
    flag_width s "fok" _ (.inr (.inr (.inr rfl))), probe_one, Block.mux_work,
    work_Field, work_Pack, work_TableParse, work_MonoMul, work_ScaleG, work_GInvT,
    work_MatMulT, work_LutCoefs, work_Aut, work_RAdd, work_RSub, work_VecMat,
    work_Decode, work_Mask, work_Frame, h1, h2, h3, h.table, Block.monomial_work _ hk,
    Block.scaleG_work _ _ hk, Block.digits_work, Block.matMulT_work _ _ _ _ hk,
    Block.lutCoefs_work _ hk, Block.automorphism_work _ _ hk, Block.ringAdd_work _ hk,
    Block.ringSub_work _ hk, Block.vecMat_work _ _ _ hk, Block.decode_work hk, Block.mask_work,
    rounds_const, rounds_geometric, h.width, decCost, stepCost, Nat.add_assoc,
    Nat.add_zero, Nat.zero_add, one_mul]

theorem key_work {s k : ℕ} (hs : 0 < s) (hk : 0 < k) :
    (standard (explutCircuit s) k "keyGen").work =
      keyCost k (envG s k) (envG s k "K" - 1) (k - 1) (envG s k "W" - 1) := by
  obtain ⟨a, ha, _, _, hb⟩ := algorithm?_keyGen s
  refine (standard_work _ _ _ ha).trans ?_
  exact (congrArg (fun b => nodeWork (explutCircuit s) k library b (envG s k)) hb).trans
    (keyNode s k _ (sizes hs hk))

theorem dec_work {s k : ℕ} (hs : 0 < s) (hk : 0 < k) :
    (standard (explutCircuit s) k "dec").work =
      decCost k (envG s k) (envG s k "K" - 1) (k - 1) (envG s k "W" - 1) := by
  obtain ⟨a, ha, _, _, hb⟩ := algorithm?_dec s
  refine (standard_work _ _ _ ha).trans ?_
  exact (congrArg (fun b => nodeWork (explutCircuit s) k library b (envG s k)) hb).trans
    (decNode s k _ (sizes hs hk))

end AdvancedCryptography.ExpLUT.Arch.NAND
