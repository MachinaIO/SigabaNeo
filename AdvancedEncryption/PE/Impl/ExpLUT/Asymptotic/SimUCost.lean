import PE.Impl.ExpLUT.Asymptotic.KeyProposalBudget
import PE.Impl.ExpLUT.Prog.RedKeyTRows

/-! Register lengths and running time of the simulated correction-vector routine. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.SimCandidate
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime
open RedKeyT (uScr uRowT rktURowsC top_of_inputs)
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

def stdX (D : Dims) (M : ℕ) (v14 v17 v18 v19 : ℕ) (r : Fin 64) : ℕ :=
  if r = rB1 then 1 else if r = rZ then D.N * D.K else if r = 14 then v14 else
    if r = 17 then v17 else if r = 18 then v18 else if r = 19 then v19 else M

section
variable (D : Dims) (M : ℕ) (v14 v17 v18 v19 : ℕ)
theorem stdX_rB1 : stdX D M v14 v17 v18 v19 rB1 = 1 := by simp [stdX]
theorem stdX_rZ : stdX D M v14 v17 v18 v19 rZ = D.N * D.K := by simp [stdX]
theorem stdX_14 : stdX D M v14 v17 v18 v19 14 = v14 := by simp [stdX]
theorem stdX_17 : stdX D M v14 v17 v18 v19 17 = v17 := by simp [stdX]
theorem stdX_18 : stdX D M v14 v17 v18 v19 18 = v18 := by simp [stdX]
theorem stdX_19 : stdX D M v14 v17 v18 v19 19 = v19 := by simp [stdX]
theorem stdX_other (r : Fin 64) (h1 : r ≠ rB1) (h2 : r ≠ rZ) (h3 : r ≠ 14) (h5 : r ≠ 17)
    (h6 : r ≠ 18) (h4 : r ≠ 19) : stdX D M v14 v17 v18 v19 r = M := by
  simp [stdX, h1, h2, h3, h4, h5, h6]
end

theorem stdX_inputs (D : Dims) (M : ℕ) (hn : D.N ≤ M) (hk : D.K ≤ M) (h1 : 1 ≤ M) (hnk : D.N*D.K ≤ M) (v14 v17 v18 v19 : ℕ) (h14 : v14 ≤ M) (h17 : v17 ≤ M) (h18 : v18 ≤ M)
    (h19 : v19 ≤ M) : RingInputs M D.N D.K (layout M D.N D.K (stdX D M v14 v17 v18 v19)) := by
  apply layout_inputs
  · intro r; unfold stdX; split_ifs
    · exact h1
    · exact hnk
    · exact h14
    · exact h17
    · exact h18
    · exact h19
    · exact le_rfl
  · exact hnk
  · exact hn
  · exact hk

theorem le_stdX (D : Dims) (M : ℕ) (v14 v17 v18 v19 : ℕ) (c : Fin 64 → ℕ) (hc : ∀ r, c r ≤ M) (h1 : c rB1 ≤ 1)
    (hz : c rZ ≤ D.N * D.K) (h14 : c 14 ≤ v14) (h17 : c 17 ≤ v17) (h18 : c 18 ≤ v18)
    (h19 : c 19 ≤ v19) : c ≤ stdX D M v14 v17 v18 v19 := by
  intro r
  unfold stdX
  split_ifs with a1 a2 a3 a5 a6 a4
  · subst a1; exact h1
  · subst a2; exact hz
  · subst a3; exact h14
  · subst a5; exact h17
  · subst a6; exact h18
  · subst a4; exact h19
  · exact hc r


noncomputable def uClock (D : Dims) (M I : ℕ) :=
  ringOneTime M D.N D.K + prefixTime M (bhPrefixLength D) + gatherTime M D.N D.K I D.K +
  (setting D).E.W*uRowT M D.N D.K (2*D.N) +
  ((32*(setting D).E.W+4)+(32*D.K+4)+20)*(2*M+5) +
  decomposeRowsTime M D.N D.K D.K (setting D).E.W

theorem correctionVector {D : Dims} {M I : ℕ} (ctx : Candidate.Room D M I) (hNK : D.N*D.K ≤ M)
    (hn : D.N ≤ M) (hk : D.K ≤ M) (h1m : 1 ≤ M)
    (v14 v17 v18 v19 : ℕ) (h14 : v14 ≤ M) (h17 : v17 ≤ M) (h18 : v18 ≤ M) (h19 : v19 ≤ M) :
    Cert (MVM.compile (uC D)) (layout M D.N D.K (stdX D M v14 v17 v18 v19))
      (layout M D.N D.K (stdX D M v14 v17 v18 v19)) (uClock D M I) := by
  have hsingle : D.K*(D.N*D.K) ≤ M := by have := ctx.negative; omega
  have hfull : (setting D).E.W*(D.K*(D.N*D.K)) ≤ M := by have := ctx.source; omega
  let b0 := stdX D M v14 v17 v18 v19
  have h0 := stdX_inputs D M hn hk h1m hNK v14 v17 v18 v19 h14 h17 h18 h19
  have hb0 : b0 rB1 = 1 := stdX_rB1 _ _ _ _ _ _
  -- ring one
  have p1 := compile_ringOneC M D.N D.K b0 h0 hb0 (Nat.mul_pos D.N_pos D.K_pos)
  let b1 := ringOneResult D.N D.K b0
  have h1 : RingInputs M D.N D.K (layout M D.N D.K b1) := ringOneResult_inputs _ _ _ b0 h0
  -- bRowC
  have p2 := layout_copy M D.N D.K b1 h1.top 0 14 (by simp [b1, ringOneResult, b0, stdX]; exact h14)
  have hpre : bhPrefixLength D ≤ M := (Nat.mul_le_mul_right _ ctx.sizes.source).trans ctx.offsets
  have p3 := compile_prefixC M D.N D.K _ b1 h1 (by simp [b1, ringOneResult, b0, stdX]) hpre
  let b2 := prefixResult (bhPrefixLength D) b1
  have h2 : RingInputs M D.N D.K (layout M D.N D.K b2) := prefixResult_inputs _ _ _ _ b1 h1 hpre
  have hidx : ∀ j ∈ bRowIdx D, j ≤ I := by
    intro j hj
    simp only [bRowIdx, List.mem_map, List.mem_ofFn] at hj
    obtain ⟨x, _, rfl⟩ := hj
    exact (Enum.index_lt x).le.trans ctx.sizes.source
  have hlen : (bRowIdx D).length = D.K := by
    rw [bRowIdx, List.length_map, List.length_ofFn]
  have p4 := compile_gatherC M D.N D.K I (bRowIdx D) b2 h2
    (by simp [b2, prefixResult, b1, ringOneResult, b0, stdX])
    (by simp [b2, prefixResult, b1, ringOneResult, b0, stdX])
    ctx.offsets hidx (by rw [hlen]; omega)
  rw [hlen] at p4
  let b3 := Function.update (gatherBase M b2) 4 (D.K * (D.N * D.K))
  have h3 : RingInputs M D.N D.K (layout M D.N D.K b3) :=
    (gatherBase_inputs _ _ _ b2 h2).update_layout _ _ hsingle
  have p5 := layout_copy_update M D.N D.K b3 h3.top rUb 4
  let b4 := Function.update b3 rUb (D.K * (D.N * D.K))
  have e5 : Function.update b3 rUb (b3 4) = b4 := by simp [b4, b3]
  rw [e5] at p5
  have h4 : RingInputs M D.N D.K (layout M D.N D.K b4) :=
    h3.update_layout _ _ hsingle
  -- the row queues
  have p6 := layout_copy M D.N D.K b4 h4.top rUz 17
    (by simp [b4, b3, gatherBase, b2, prefixResult, b1, ringOneResult, b0, stdX]; exact h17)
  have p7 := layout_clear_update M D.N D.K b4 h4.top AdvancedEncryption.ExpLUT.Prog.rUp
  let b5 := Function.update b4 AdvancedEncryption.ExpLUT.Prog.rUp 0
  have h5 : RingInputs M D.N D.K (layout M D.N D.K b5) := h4.update_layout _ _ (by omega)
  have p8 := layout_clear_update M D.N D.K b5 h5.top rUg
  let b6 := Function.update b5 rUg 0
  have h6 : RingInputs M D.N D.K (layout M D.N D.K b6) := h5.update_layout _ _ (by omega)
  have hrows : (List.ofFn fun i : Fin (setting D).E.W => i.val).length = (setting D).E.W := by
    rw [List.length_ofFn]
  have p9 := rktURowsC M D.N D.K (2 * D.N) (rowExponent D)
    (List.ofFn fun i : Fin (setting D).E.W => i.val) b6 h6
    (by simp [b6, b5, b4, b3, gatherBase, b2, prefixResult, b1, ringOneResult, b0, stdX])
    (by simp [b6, b5, b4, b3, gatherBase, b2, prefixResult, b1, ringOneResult, b0, stdX])
    (by intro r hr
        simp only [uScr, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [b6, b5, b4, b3, gatherBase, b2, prefixResult, b1, ringOneResult, b0, stdX])
    (fun i _ => (rowExponent_lt D i).le) ctx.exponent hk
    (by simp only [b6, b5, b4, Function.update_apply]; simp; exact ctx.negative)
    (by rw [hrows]; simpa [b6, b5] using ctx.publicRows)
    (by rw [hrows]; simpa [b6, b5] using ctx.publicRows)
  rw [hrows] at p9
  let b7 := Function.update (Function.update b6 rUg (b6 rUg + (setting D).E.W * (D.N * D.K))) AdvancedEncryption.ExpLUT.Prog.rUp
    (b6 AdvancedEncryption.ExpLUT.Prog.rUp + (setting D).E.W * (D.N * D.K))
  have hW : (setting D).E.W * (D.N * D.K) ≤ M := by exact ctx.publicRows
  have h7 : RingInputs M D.N D.K (layout M D.N D.K b7) :=
    (h6.update_layout _ _ (by simp [b6]; exact hW)).update_layout _ _ (by simp [b6, b5]; exact hW)
  have p10 := layout_copy M D.N D.K b7 h7.top rQa AdvancedEncryption.ExpLUT.Prog.rUp
    (by simp [b7, b6, b5, b4, b3, gatherBase, b2, prefixResult, b1, ringOneResult, b0, stdX]
        exact hW)
  have p11 := layout_copy M D.N D.K b7 h7.top rQb rUg
    (by simp [b7, b6, b5, b4, b3, gatherBase, b2, prefixResult, b1, ringOneResult, b0, stdX]
        exact hW)
  have hWM : (setting D).E.W ≤ M := ctx.width
  have hKM : D.K ≤ M := hk
  have p12 := layout_nat_update M D.N D.K b7 h7 rQc rB1 (by decide) _
    (by simp [b7, b6, b5, b4, b3, gatherBase, b2, prefixResult, b1, ringOneResult, b0, stdX]) hWM
  let b8 := Function.update b7 rQc (setting D).E.W
  have h8 : RingInputs M D.N D.K (layout M D.N D.K b8) := h7.update_layout _ _ hWM
  have p13 := layout_nat_update M D.N D.K b8 h8 rQk rB1 (by decide) _
    (by simp [b8, b7, b6, b5, b4, b3, gatherBase, b2, prefixResult, b1, ringOneResult, b0, stdX])
    hKM
  let b9 := Function.update b8 rQk D.K
  have h9 : RingInputs M D.N D.K (layout M D.N D.K b9) := h8.update_layout _ _ hKM
  have k9 (r : Fin 64) (hr : r ∉ [0, 1, 2, 3, 4, 5, 6, 7, rUb, AdvancedEncryption.ExpLUT.Prog.rUp, rUg, rQc, rQk]) :
      b9 r = stdX D M v14 v17 v18 v19 r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [b9, b8, b7, b6, b5, b4, b3, gatherBase, b2, prefixResult, b1, ringOneResult, b0, hr]
  have hsx (r : Fin 64) (hr : r ∉ [0, 1, 2, 3, 4, 5, 6, 7, rUb, AdvancedEncryption.ExpLUT.Prog.rUp, rUg, rQc, rQk])
      (h1 : r ≠ rB1) (h2 : r ≠ rZ) (h3 : r ≠ 14) (h5 : r ≠ 17) (h6 : r ≠ 18) (h4 : r ≠ 19) :
      b9 r = M := by
    rw [k9 r hr, stdX_other _ _ _ _ _ _ r h1 h2 h3 h5 h6 h4]
  have p14 := compile_decRowsC M D.N D.K D.K (setting D).E.W b9 h9
    (by rw [k9 _ (by decide), stdX_rB1])
    (by rw [k9 rZ (by decide), k9 rQx (by decide), stdX_rZ,
      stdX_other _ _ _ _ _ _ rQx (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hNK)
    (by rw [k9 rZ (by decide), k9 rIa (by decide), stdX_rZ,
      stdX_other _ _ _ _ _ _ rIa (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hNK)
    (by rw [hsx rTd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hNK)
    (by rw [hsx rY (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hNK)
    (by simp [b9])
    (by rw [hsx rCK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp only [b9, Function.update_self]; exact hKM)
    (by rw [hsx rU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hKM)
    (by rw [hsx rZq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]
        exact hsingle)
    (by simp [b9, b8])
    hfull
  let b10 := Function.update b9 rDq ((setting D).E.W * (D.K * (D.N * D.K)))
  have h10 : RingInputs M D.N D.K (layout M D.N D.K b10) :=
    h9.update_layout _ _ hfull
  have p15 := layout_copy M D.N D.K b10 h10.top rVu rDq
    (by have := top_of_inputs h10 rDq
        rw [show b10 rVu = b9 rVu by simp [b10], hsx rVu (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
        exact this)
  have hout : b10 ≤ stdX D M v14 v17 v18 v19 := by
    apply le_stdX _ _ _ _ _ _ _ (top_of_inputs h10)
    · simp only [b10, Function.update_of_ne (by decide : rB1 ≠ rDq)]
      rw [k9 _ (by decide), stdX_rB1]
    · simp only [b10, Function.update_of_ne (by decide : rZ ≠ rDq)]
      rw [k9 _ (by decide), stdX_rZ]
    · simp only [b10, Function.update_of_ne (by decide : (14 : Fin 64) ≠ rDq)]
      rw [k9 _ (by decide), stdX_14]
    · simp only [b10, Function.update_of_ne (by decide : (17 : Fin 64) ≠ rDq)]
      rw [k9 _ (by decide), stdX_17]
    · simp only [b10, Function.update_of_ne (by decide : (18 : Fin 64) ≠ rDq)]
      rw [k9 _ (by decide), stdX_18]
    · simp only [b10, Function.update_of_ne (by decide : (19 : Fin 64) ≠ rDq)]
      rw [k9 _ (by decide), stdX_19]
  have all := p1.seq ((p2.seq (p3.seq (p4.seq p5))).seq (p6.seq (p7.seq (p8.seq
    (p9.seq (p10.seq (p11.seq (p12.seq (p13.seq (p14.seq p15))))))))))
  rw [uC, bRowC, saveQueueC]
  apply all.mono le_rfl (layout_mono _ _ _ hout)
  unfold uClock
  ring_nf
  omega

end AdvancedEncryption.ExpLUT.Asymptotic.SimCandidate
