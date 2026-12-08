import PE.RingBTVW.LayerCipherGateCost
import PE.RingBTVW.LayerCipherLoaderCost

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Tape
open SigabaNeo.Tape.ValVM SigabaNeo.Tape.Prog SigabaNeo.Tape.Prog.StepT SigabaNeo.Tape.Sym Family

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem gate_inputs (N K k : ℕ) (gad : List Bool) (r : ℕ)
    (shape : r = 1 ∨ r = 2) (word : gad.length = lenA N K k r) (i : Fin 132) :
    (cipherGateStore N K k r gad i).length ≤ bnd [0,N,K,k,1] (if r = 1 then σSt2 else σStG2) i := by
  by_cases blank : (22 ≤ i.val ∧ i.val < 86) ∨ 95 ≤ i.val
  · simp [cipherGateStore,blank]
  have active : i.val < 22 ∨ (86 ≤ i.val ∧ i.val ≤ 94) := by omega
  rcases i with ⟨j,hj⟩
  change j < 22 ∨ (86 ≤ j ∧ j ≤ 94) at active
  rcases shape with rfl | rfl <;> rcases active with hj' | ⟨lo,hi⟩ <;> interval_cases j
  all_goals try exact Nat.zero_le _
  all_goals change _ ≤ pEval [0,N,K,k,1] (aGet _ _)
  all_goals conv_rhs => arg 2; reduce
  all_goals simp [cipherGateStore,lenA,length_zeroW,length_oneW,word,pEval,mEval] <;> ring_nf <;> exact le_rfl

/-- The bounds installed by the two physical loaders meet the arithmetic
certificates on every gate tape, including the operand slots and scratch. -/
theorem loaded_gate_inputs (S n : ℕ) (hS : 0 < S) :
    let out := (BggLoaderCost.familyLoaders S n).lenBoundT (Decryption.circuitEntry S hS n)
    (fun i => out (DecLayout.bggPort (tS i))) ≤ bnd (cipherStepEnv S n) σSt2 ∧
      (fun i => out (DecLayout.gswPort (tS i))) ≤ bnd (cipherStepEnv S n) σStG2 := by
  let m := parameterIndex S n
  let N := degree m
  let K := modulusBits m
  let k := K+1
  have ports (i : Fin 132) := BggLoaderCost.static_lengths S n N K (columns m) (tS i)
    (by intro eq; have := congrArg Fin.val eq; change i.val = 133+_ at this; omega)
    (by intro eq; have := congrArg Fin.val eq; change i.val = 133+_ at this; omega)
    (Decryption.circuitEntry S hS n)
  constructor
  · intro i
    apply (ports i).1.le.trans
    rw [bggTemplate,enc_tS]
    exact gate_inputs N K k _ 1 (Or.inl rfl) (by simp [lenA,length_gadW,k]) i
  · intro i
    apply (ports i).2.le.trans
    rw [gswTemplate,enc_tS]
    exact gate_inputs N K k _ 2 (Or.inr rfl) (BggLoaderCost.gswGadget_length ..) i

/-- An embedded step returns its local tapes within the same budget, even when
the physical bank contains additional live words. -/
theorem gate_outputs {k} (e : Fin 132 ↪ Fin k) (env : List ℕ) (l : Fin k → ℕ) :
    ((l ∘ e ≤ bnd env σSt2) →
      (fun i => ((simStepP ginvTopP).map e).lenBoundT l (e i)) ≤ bnd env σSt2) ∧
    ((l ∘ e ≤ bnd env σStG2) →
      (fun i => ((simStepP ginvGswP).map e).lenBoundT l (e i)) ≤ bnd env σStG2) := by
  constructor
  · intro h i
    simp only [lenBoundT_map_apply]
    exact ((xsound_simStepP env trivial _ h).1 i).trans (aLe_spec env aLe_out_top i.val)
  · intro h i
    simp only [lenBoundT_map_apply]
    exact ((xsound_simStepG env trivial _ h).1 i).trans (aLe_spec env aLe_out_gsw i.val)

/-- The balanced addition tree has logarithmic depth in the layer count. -/
theorem tree_rounds (m : ℕ) : treeHeight (degree m) (digits m) = 65+6*roundLog m := by
  have formula (N k : ℕ) : treeHeight N k = Nat.clog 2 (2*k*N+1) := by
    rw [treeHeight,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  rw [formula,digits]
  have pow : 2^(64+6*roundLog m) = 2*modulusBits m*degree m := by
    unfold modulusBits degree
    rw [show 64+6*roundLog m = (1+(27+2*roundLog m))+(36+4*roundLog m) by omega,
      pow_add,pow_add,pow_one]
  have upper : 2^(65+6*roundLog m) = 2*(2*modulusBits m*degree m) := by
    rw [show 65+6*roundLog m = 64+6*roundLog m+1 by omega,pow_succ,pow,Nat.mul_comm]
  have hk : 2 ≤ modulusBits m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ 27+2*roundLog m by omega)
  have hN : 0 < degree m := Nat.two_pow_pos _
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    rw [upper]
    nlinarith [Nat.mul_le_mul_right (degree m) hk]
  · have lt := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
          (show 2^(64+6*roundLog m) < 2*(modulusBits m+1)*degree m+1 by rw [pow]; nlinarith)
    omega

theorem tree_rounds_log_bound (S n : ℕ) :
    treeHeight (degree (parameterIndex S n)) (digits (parameterIndex S n)) ≤
      65+6*(Nat.clog 2 (3+S*1020)+Nat.clog 2 (n+1)) := by
  rw [tree_rounds]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold roundLog parameterIndex
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have scale : (128*(3+n*(S*1020))+127)/128 = 3+n*(S*1020) := by omega
  rw [scale]
  apply le_trans _ (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) (3+S*1020))
    (Nat.le_pow_clog (by decide : 1<2) (n+1)))
  nlinarith

end AdvancedEncryption.RingBTVW.LayerProgram
