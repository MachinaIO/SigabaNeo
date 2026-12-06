import PE.Impl.ExpLUT.Asymptotic.KeyTapeBudget
import PE.Impl.ExpLUT.Asymptotic.Reduction

/-! The simulated zero trapdoor and the compiled key preparation in phase M2. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime
open AdvancedEncryption.ExpLUT.Prog.RedKeyMid

def prepareTime (M N K : ℕ) := (32*M+4)*(2*M+5)+((2*M+5)+(appendAllowance M+KeyEval.prepareClock M N K))

private theorem prepareAt (cfg : ReductionConfig) (x : ℕ) (b : Fin 64 → ℕ)
    (address : cfg.D.b = 22) (cap : KeyEval.Capacity (KeyEval.budget cfg.D x) cfg.D.N cfg.D.K)
    (h : RingInputs (KeyEval.budget cfg.D x) cfg.D.N cfg.D.K
      (layout (KeyEval.budget cfg.D x) cfg.D.N cfg.D.K b))
    (hb : b rB1 = 1) (hpub : b 2 ≤ x) :
    let D := cfg.D
    let M := KeyEval.budget D x
    Cert (MVM.compile (@m2C cfg)) (layout M D.N D.K b)
      (layout M D.N D.K (fun _ => M)) (prepareTime M D.N D.K) := by
  let D := cfg.D
  let M := KeyEval.budget D x
  let t := codecSize (matE D (Wb D) (Fin D.K))
  obtain ⟨hx,hp,ht,_,hw⟩ := KeyEval.budget_bounds D x
  have hs : b 2+t ≤ M := by dsimp only [M, KeyEval.budget,t]; omega
  let b1 := Function.update b 6 t
  let b2 := Function.update b1 0 (b 2)
  let b3 := Function.update b2 0 (b 2+t)
  have h1 := h.update_layout 6 t ht
  have h2 := h1.update_layout 0 (b 2) (hpub.trans hx)
  have h3 := h2.update_layout 0 (b 2+t) hs
  have p0 := layout_nat_update M D.N D.K b h 6 rB1 (by decide) t hb ht
  have p1 := layout_copy_update M D.N D.K b1 h1.top 0 2
  have p2 := layout_append_uniform M D.N D.K b2 h2.top 0 6 (by simpa [b2,b1] using hs)
  simp only [b1,Function.update_of_ne (by decide : (2:Fin 64) ≠ 6)] at p1
  have e2 : b2 0+b2 6 = b 2+t := by simp [b2,b1]
  rw [e2] at p2
  have p3 := KeyEval.prepare_cert D M address cap hw hp ht
    (layout M D.N D.K b3) h3
  apply (p0.seq (p1.seq (p2.seq p3))).mono le_rfl le_rfl
  unfold prepareTime
  gcongr

theorem prepareProgram (n x : ℕ) (b : Fin 64 → ℕ)
    (h : RingInputs (KeyEval.budget (dims n) x) (dims n).N (dims n).K
      (layout (KeyEval.budget (dims n) x) (dims n).N (dims n).K b))
    (hb : b rB1 = 1) (hpub : b 2 ≤ x) :
    let D := dims n
    let M := KeyEval.budget D x
    Cert (MVM.compile (@m2C (reductionConfig n))) (layout M D.N D.K b)
      (layout M D.N D.K (fun _ => M)) (prepareTime M D.N D.K) :=
  prepareAt (reductionConfig n) x b rfl (KeyEval.budget_capacity n x) h hb hpub

theorem polynomial_prepare {x : ℕ → ℕ} (hx : PolynomiallyBounded x) :
    PolynomiallyBounded (fun n => prepareTime (KeyEval.budget (dims n) (x n)) (dims n).N (dims n).K) := by
  have hm := KeyEval.polynomial_budget hx
  have hp := KeyEval.polynomial_prepareClock hm
  simp only [prepareTime, appendAllowance]
  exp_poly

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost
