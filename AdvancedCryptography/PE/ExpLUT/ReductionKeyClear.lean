import PE.ExpLUT.ReductionKeyState
import PE.ExpLUT.ReductionOracleKeyChPost

/-!
# The run of the own algorithm `key`: its end and `clear1`

`clearSpec`: from contents that agree with the encoding off the buffers `clear1` zeroes, the
answer buffers and with `vok = 1` and the answer word in `ans`, the node `keyEnd` writes the
constant `Kn` (the answer length) into `al` and `clear1` zeroes the scratch buffers: the result
is the encoding with the answer word (`withAns`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib
open Arch Oracle

theorem kn_not_clr : "r.Kn" ∉ kclrL := by decide +kernel

/-- **`keyEnd` and `clear1`** leave the encoding with the answer word. -/
theorem clearSpec : ClearSpec := by
  intro C A kA a inst il env st s G ans hW hG hF hvok hlen hans hk
  have hn := kkept_not_clr
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn
  obtain ⟨hn1, hn2, -, hn4⟩ := hn
  obtain ⟨G1, e1, f1, k1, v1⟩ := run_keyEnd C A kA a s env G hF 1 hvok
  have hZ : G1 "r.Z" = List.replicate (Zlen C) 0 := by
    rw [k1 _ (by decide), hk _ hn4 (by decide) (by decide), kfE_Z]
  rw [Node.runAll_append, e1, pure_bind, Node.runAll_cons,
    run_clear1 C A kA a env s G1 (scratchLen_of C f1) hZ, pure_bind, Node.runAll_nil, encS_eq,
    withAns_Eg]
  rw [Eg_congr C (G := ansU C (fE C inst il st) ans) ?_]
  · intro x _
    by_cases hc : x ∈ kclrL
    · have h1 : x ≠ "r.al" := fun h => hn2 (h ▸ hc)
      have h2 : x ≠ "r.ans" := fun h => hn1 (h ▸ hc)
      simp only [zero1, kclr1_eq, hc, ite_true, ansU, Function.update_of_ne h1,
        Function.update_of_ne h2]
      exact (fE_none C inst il st x (kscr_not_val x (kclr_scr hc))).symm
    · simp only [zero1, kclr1_eq, hc, ite_false]
      by_cases ha : x = "r.al"
      · subst ha
        rw [v1, ite_eq_left_iff.mpr (fun h => absurd one_ne_zero h), hk _ kn_not_clr (by decide) (by decide), kfE_Kn]
        simp [ansU, hlen]
      · rw [k1 x ha]
        by_cases hb : x = "r.ans"
        · subst hb
          rw [hans]
          simp [ansU]
        · rw [hk x hc hb ha]
          simp only [ansU, Function.update_of_ne ha, Function.update_of_ne hb]

end AdvancedCryptography.ExpLUT.Red.Key

end
