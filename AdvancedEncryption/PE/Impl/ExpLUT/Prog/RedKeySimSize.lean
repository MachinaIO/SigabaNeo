import PE.Impl.ExpLUT.Prog.RedKeyMTail
import PE.Impl.ExpLUT.Prog.KeyTrySize

/-! Family-independent transition-table estimates for the simulated key suffix. -/
namespace AdvancedEncryption.ExpLUT.Prog.RedKeyT
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM SigabaNeo.Encode Cslib
open AdvancedEncryption.ExpLUT.Prog

theorem wtURowC (K k : ℕ) : codeWeight (uRowC K k) ≤ 9 * K + 3 * k + 100 := by
  have h1 := weight_natC rQc rB1 K
  have h2 := weight_natC rQk rB1 k
  simp only [uRowC, uGadC, uPubC, gadRecC, grBody, autQC, autQBody, ipC, ipBody, codeWeight]
  omega

theorem wtURowsC (K E : ℕ) (e : ℕ → ℕ) : ∀ is : List ℕ, (∀ i ∈ is, e i ≤ E) →
    codeWeight (uRowsC K e is) ≤ is.length * (9 * K + 3 * E + 101) + 1
  | [], _ => by simp [uRowsC, codeWeight]
  | i :: is, h => by
    have hi := (wtURowC K (e i)).trans (by have := h i (by simp); omega :
      9 * K + 3 * e i + 100 ≤ 9 * K + 3 * E + 100)
    have ih := wtURowsC K E e is (fun j hj => h j (by simp [hj]))
    simp only [uRowsC, codeWeight, List.length_cons]
    nlinarith

theorem wtUC_of (D : Dims) (R G : ℕ)
    (hr : codeWeight (uRowsC D.K (rowExponent D)
      (List.ofFn fun i : Fin (setting D).E.W => i.val)) ≤ R)
    (hg : codeWeight (gatherC D.N D.K (bRowIdx D)) ≤ G) :
    codeWeight (uC D) ≤ R + G + 3 * (D.N * D.K) + 3 * bhPrefixLength D +
      3 * (setting D).E.W + 3 * D.K + 300 := by
  have h1 := weight_ringOneC D.N D.K
  have h2 := weight_prefixC (bhPrefixLength D)
  have h3 := weight_natC rQc rB1 (setting D).E.W
  have h4 := weight_natC rQk rB1 D.K
  have hd : codeWeight decRowsC ≤ 100 := by decide
  simp only [uC, bRowC, saveQueueC, codeWeight]
  linarith

theorem wtSimTry_of (D : Dims) (B r Wd Wu Wa : ℕ) (hd : codeWeight (keyDigitsC D) ≤ Wd)
    (hu : codeWeight (uC D) ≤ Wu) (ha : codeWeight (assembleC D) ≤ Wa) :
    codeWeight (simTryKeyC D (uC D) B r) ≤ Wd + Wu + Wa +
      3 * (Enum.list (α := ZIdxS D)).length + 3 * (Enum.list (α := PIdxS D)).length +
      (D.K + 3 * D.N + 3 * B + 3 * (D.K - B) + 3 * (Enum.list (α := PIdxD D)).length +
        3 * codecSize (keyEnc D) + 119) + 200 := by
  have h1 := weight_natC rVm rB1 (Enum.list (α := ZIdxS D)).length
  have h2 := weight_natC rVn rB1 (Enum.list (α := PIdxS D)).length
  have h3 := weight_acceptC D B r
  have hm : codeWeight mvSubC ≤ 100 := by decide
  simp only [simTryKeyC, simProposalKeyC, simProposalC, simCorrectionC, codeWeight]
  linarith


end AdvancedEncryption.ExpLUT.Prog.RedKeyT
