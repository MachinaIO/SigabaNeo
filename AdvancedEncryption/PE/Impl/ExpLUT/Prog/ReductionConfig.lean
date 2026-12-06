import PE.Impl.ExpLUT.Prog.RedKeyMTail
import PE.Impl.ExpLUT.Prog.RedPubPDc

/-! # Numerical conditions used by the key reduction circuit -/

namespace AdvancedEncryption.ExpLUT.Prog

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM Cslib Cslib.Probability Params

class ReductionConfig where
  D : Dims
  bits : ℕ
  radius : ℕ
  box : KeyBoxes D
  address : D.b = 22
  spacious : wSt * 2^7 ≤ 2 * D.N
  degree : 2 ≤ D.N
  address_mod : 2^D.b ≤ D.q
  address_bits : D.b < D.K
  box_mod : 2^bits ≤ D.q
  box_bits : bits ≤ D.K
  diameter : 2 * radius < 2^bits
  double_box : 2^(bits+1) ≤ D.q
  count_mod : 2*(D.K - bits) < D.q
  box_eq : box = kbOf D bits box_mod radius

noncomputable instance (priority := low) concreteReductionConfig : ReductionConfig where
  D := Dc
  bits := Bk
  radius := rSmall
  box := kbDc
  address := rfl
  spacious := RedPubP.hyps_Dc.2.1
  degree := RedPubP.hyps_Dc.1
  address_mod := (Nat.pow_le_pow_right (by decide) (show Dc.b ≤ Bk by change 22 ≤ Bk; rw [Bk_def]; decide)).trans hBk_Dc
  address_bits := by rw [RedPubP.pDc_K]; change 22 < 2^16; decide
  box_mod := hBk_Dc
  box_bits := Bk_lt_Kc.le
  diameter := small_test_conditions_Dc.1
  double_box := small_test_conditions_Dc.2.1
  count_mod := small_test_conditions_Dc.2.2
  box_eq := kbDc_def

theorem ReductionConfig.tail_law (cfg : ReductionConfig) (mpk : MPKt cfg.D) (F : BP Pos)
    (Rh : SimMat (Wb cfg.D) (Jh cfg.D) (setting cfg.D)) (w : St)
    (hw : RkMidReady mpk F Rh w) :
    (rkTailP cfg.D cfg.bits cfg.radius).law (MVM.enc cfg.D.N cfg.D.K w) =
      ((keyLaw (S := setting cfg.D) cfg.box.Big cfg.box.Small cfg.box.hBig gadDec
        (helperMap cfg.D) mpk F (simTrap (helperMap cfg.D) mpk F Rh)).map keyOfOutput).map
          (fun k => inputStore (0 : Fin 105) ((skEnc cfg.D).enc (mpk, k))) := by
  rw [cfg.box_eq]
  exact law_rkTailP cfg.D.hK cfg.bits cfg.radius cfg.box_mod cfg.box_bits cfg.diameter
    cfg.double_box cfg.count_mod mpk F Rh w hw

end AdvancedEncryption.ExpLUT.Prog
