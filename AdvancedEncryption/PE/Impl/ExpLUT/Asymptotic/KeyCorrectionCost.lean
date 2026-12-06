import PE.Impl.ExpLUT.Asymptotic.KeyProposalBudget
import PE.Impl.ExpLUT.Prog.KeyTightCorr

/-! Uniform cost of enumerating the correction coordinates. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.Candidate
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime
variable {D : Dims} {M I : ℕ}

noncomputable def corrTime (D : Dims) (M I : ℕ) := (2*M+5)+(nPI D * KeyTight.tStepT D M I+(2*M+5))

theorem correction (ctx : Room D M I) (b : Fin 64 → ℕ) (h : RingInputs M D.N D.K (layout M D.N D.K b))
    (hb : b rB1 = 1) (hz : b rZ ≤ D.N*D.K) (hx : D.N*D.K ≤ b rQx) (hy : D.N*D.K ≤ b rQy) :
    Cert (MVM.compile (correctionC D)) (layout M D.N D.K b)
      (layout M D.N D.K (Function.update (correctionBase M b) 18 (nPI D*(D.N*D.K)))) (corrTime D M I) := by
  exact KeyTight.tCorrectionC D M I b h hb hz hx hy
    ((Nat.mul_le_mul_right _ ctx.sizes.candidate).trans ctx.offsets)
    ctx.offsets (by simpa [two_mul] using ctx.negative) ctx.exponent
    ctx.sizes.trap ctx.sizes.digits ctx.sizes.candidate

end AdvancedEncryption.ExpLUT.Asymptotic.Candidate
