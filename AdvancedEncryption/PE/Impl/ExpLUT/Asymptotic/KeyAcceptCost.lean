import PE.Impl.ExpLUT.Prog.KeyTimeOutput
import PE.Impl.ExpLUT.Prog.RedKeyTAcc
import PE.Impl.ExpLUT.Asymptotic.FamilyPolynomial

/-! Parameterized resource certificate for box testing and issuing the rejection word. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.Candidate
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime

noncomputable def acceptClock (D : Dims) (B M : ℕ) :=
  RedKeyT.accT D M B (nPI D)

theorem accept (D : Dims) (B r M : ℕ) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b)) (hb : b rB1 = 1)
    (hz : b rZ ≤ D.N * D.K) (h1 : 1 ≤ M) (hB : B ≤ D.K)
    (hq : nPI D ≤ M) (hlen : codecSize (keyEnc D) ≤ M) :
    let c := RedKeyT.accOut D M B b
    Cert (MVM.compile (acceptC D B r)) (layout M D.N D.K b) (layout M D.N D.K c)
      (acceptClock D B M) ∧ RingInputs M D.N D.K (layout M D.N D.K c) := by
  refine ⟨RedKeyT.rktAcceptC D M B r (nPI D) b h hb hz h1 hB le_rfl hq hlen, ?_⟩
  have hi := acceptInitResult_inputs D M B b h h1 hB hq
  have hh := RedKeyT.bxBase_inputs M D.N D.K _ hi
  exact (hh.update_layout rTx 1 h1).update_layout 19 _ (max_le (by simpa using h.top (tR 19)) hlen)

end AdvancedEncryption.ExpLUT.Asymptotic.Candidate
