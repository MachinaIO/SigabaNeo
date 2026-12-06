import PE.Impl.ExpLUT.Asymptotic.Machines
import PE.Impl.ExpLUT.AH.Correct

/-! # Correctness at every security index -/

namespace AdvancedEncryption.ExpLUT.Asymptotic

open SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Matrix Cslib Cslib.Probability
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram Prog
open scoped ENNReal

set_option maxRecDepth 4096
attribute [local irreducible] internalImpl

variable (n : ℕ)


section Laws
variable (D : Dims) (I : Impl PE.sig) (kb : KeyBoxes D) (χ χfl : PMF (Rg D))

theorem impl_dec (hd : DecSpec D predLen (I.machine .dec)) (sk : SKt D) (C : List Bool)
    (ct : CTt D) (hC : C.length ≤ predLen) :
    dec (U := univ w8) params I ((skEnc D).enc sk) C ((ctEnc D).enc ct) =
      PMF.pure (decOutW D sk C ct) := by
  unfold dec
  rw [run_of_machine' I .dec (paramsWord (univ w8) params)
    [(skEnc D).enc sk, C, (ctEnc D).enc ct] (PMF.pure ()) (fun _ => [decOutW D sk C ct])
    (fun _ => rfl) (by rw [PMF.pure_map]; exact hd.2 sk C ct hC), PMF.pure_map, PMF.pure_map]
  rfl

/-- `KeyGen` of the implementation on a predicate word. -/
theorem impl_keyGen_valid (hk : KeySpec D kb predLen (I.machine .keyGen)) (msk : MSKt D)
    (C : List Bool) (hC : C.length ≤ predLen) (hv : ValidC C) :
    keyGen (U := univ w8) params I ((mskEnc D).enc msk) C =
      (keyGenLaw (S := setting D) kb.Big kb.Small kb.hBig gadDec (helperMap D) msk
        (bpOf (Prog.progOf C))).map fun k => (skEnc D).enc (msk.mpk, k) := by
  unfold keyGen
  rw [run_of_machine' I .keyGen (paramsWord (univ w8) params) [(mskEnc D).enc msk, C]
    (keyLawW D kb msk C) (fun sk => [(skEnc D).enc sk]) (fun _ => rfl) (hk msk C hC),
    PMF.map_comp]
  unfold keyLawW
  rw [if_pos hv]
  exact PMF.map_comp _ _ _

noncomputable def corrExpW (C : List Bool) (x : Attribute w8) (μ : Bool) : PMF Bool :=
  (setupLawW D (χbin D)).bind fun v =>
    (keyGenLaw (S := setting D) kb.Big kb.Small kb.hBig gadDec (helperMap D) v.2
      (bpOf (Prog.progOf C))).bind fun k =>
      (encLawW D χ χ χfl v.1 x μ).map fun ct =>
        decide (decodeBit D (decryptRaw (helperMap D) v.2.mpk (bpOf (Prog.progOf C)) k ct) = μ)

/-- **The PE experiment of correctness is `corrExpW`** (through the encodings). -/
theorem decryptLaw_map (hs : ImplSpec D kb predLen I χ χ χfl) (hd : DecSpec D predLen (I.machine .dec)) (x : Attribute w8) (C : List Bool)
    (hv : ValidC C) (hL : C.length ≤ predLen) (μ : Bool) :
    (decryptLaw (univ w8) params I x C μ).map (fun l => decide (l = [μ])) =
      corrExpW D kb χ χfl C x μ := by
  unfold decryptLaw corrExpW
  rw [impl_setup hs.setup]
  simp only [bind, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun v => ?_)
  simp only [Function.comp_apply]
  rw [impl_keyGen_valid D I kb hs.key v.2 C hL hv]
  refine (congrArg (PMF.map _) (PMF.bind_map _ _ _)).trans ((PMF.map_bind _ _ _).trans ?_)
  refine congrArg _ (funext fun k => ?_)
  simp only [Function.comp_apply]
  rw [impl_enc hs.enc, PMF.bind_map, PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun ct => ?_)
  simp only [Function.comp_apply]
  rw [impl_dec D I hd _ C ct hL, PMF.pure_map]
  unfold decOutW
  rw [if_pos hv]
  simp


end Laws


private theorem corr_failure (D : Dims) (kb : KeyBoxes D) (fl B G n : ℕ)
    (hwidth : 2^22 ≤ (setting D).E.W)
    (hg : 1 ≤ (setting D).gfac) (hB : 1 ≤ B)
    (hc : KbCover kb G)
    (hshift : ∀ (T : Matrix (Wb D) (Fin D.K) (Rg D)), (∀ w c, cnorm (T w c) ≤ 1) →
      ∀ y p, cnorm (realTrap (S := setting D) (J := Jh D) T (gadDec y) p) ≤ G)
    (hsmall : ∀ v ∈ kb.Small, ∀ j, cnorm (v j) ≤ B)
    (hbound : ∀ t ≤ 16, 4*corrBound (setting D) (Wb D) (Jh D) t 16 (2^fl) B + 4 ≤ 2^D.K)
    (habort : ∀ (mpk : MPKt D) (F : BP Pos) T,
      (∀ y p, cnorm (T (gadDec (S := setting D) y) p) ≤ G) →
      keyLaw (S := setting D) kb.Big kb.Small kb.hBig gadDec (helperMap D) mpk F T none ≤ ((2:ℝ≥0∞)^n)⁻¹)
    (C : List Bool) (x : Attribute w8) (hout : (Prog.progOf C).output x = false) (μ : Bool) :
    corrExpW D kb (cbdR D 16) (floodR D fl) C x μ false ≤ ((2:ℝ≥0∞)^n)⁻¹ := by
  unfold corrExpW
  refine Params.PMF.bind_apply_le _ _ _ _ fun v hv => ?_
  obtain ⟨hmpk, htrap, hTχ⟩ := mem_support_setupLawW hv
  have hTs := fun w c => bin_short D _ (hTχ w c)
  unfold keyGenLaw encLawW
  rw [PMF.bind_map, hmpk]
  have hFx : (bpOf (Prog.progOf C)).eval (attrN x) = 0 := by rw [eval_bpOf, hout]; rfl
  have h8 : Lemma8 (setting D) := lemma8_canon (expRing D) rfl D.h2
    (binaryDigits _ _ _ D.q_le) (binaryDigits_g D.q_le)
  refine le_trans (decrypt_fail_le (norm D) h8 (helperMap D) (half D) v.1 (bpOf (Prog.progOf C))
    (wf_bpOf _ hwidth) rfl (attrN x) (attrN_lt _ x) hFx (msgR D μ)
    (χs := cbdR D 16) (χ := cbdR D 16) (χfl := floodR D fl) (Bχ := 16) (Bfl := 2^fl) (K := B) hg
    (fun a ha => by rw [nrm]; exact cbd_short D a ha) (fun a ha => by rw [nrm]; exact flood_short D fl a ha)
    kb.Big kb.Small kb.hBig gadDec gadZ_gadDec (realTrap v.2.T)
    (realTrap_good (helperMap D) v.1 _ v.2.T htrap)
    (fun x' hx' y => hc x' hx' _ (hshift v.2.T hTs y))
    (fun u hu j => by rw [nrm]; exact hsmall u hu j)
    (fun y ic => ((norm D).nrm_digit _ _).trans hB)
    (decodeBit D) μ (fun e he => decodeBit_half_add D μ e _ (by rwa [nrm] at he) (hbound _ le_rfl))) ?_
  exact habort v.1 _ _ (hshift v.2.T hTs)

theorem corrExpW_false_le (C : List Bool) (x : Attribute w8) (hout : (Prog.progOf C).output x = false)
    (μ : Bool) : corrExpW (dims n) (keyBox n) (cbdR (dims n) 16) (floodR (dims n) (floodBits n)) C x μ false ≤ ((2 : ℝ≥0∞)^n)⁻¹ := by
  have hsbox : (keyBox n).Small = famBall (dims n).q (dims n).N (PIdxD (dims n)) (acceptRadius n) := by
    rw [keyBox_def]; rfl
  have hr : acceptRadius n ≤ 2 ^ (boxBits n - 1) := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  refine corr_failure (dims n) (keyBox n) (floodBits n) (2^(boxBits n-1)) (2^shiftBits n) n le_rfl
    ((by norm_num : 1 ≤ 2).trans (gfac_bounds n).1) Nat.one_le_two_pow (cover n) (real_shift n) ?_ ?_ (abort n) C x hout μ
  · exact fun u hu j => ((mem_of_eq_famBall hsbox u).mp hu j).trans hr
  · intro t ht
    have h := decryption_margin n t ht
    change _ < 2^(dims n).K - 1 at h
    omega

theorem corrExpW_true_ge (C : List Bool) (x : Attribute w8) (hout : (Prog.progOf C).output x = false)
    (μ : Bool) : 1 - ((2 : ℝ≥0∞) ^ n)⁻¹ ≤ corrExpW (dims n) (keyBox n) (cbdR (dims n) 16) (floodR (dims n) (floodBits n)) C x μ true := by
  have hsum : corrExpW (dims n) (keyBox n) (cbdR (dims n) 16) (floodR (dims n) (floodBits n)) C x μ false + corrExpW (dims n) (keyBox n) (cbdR (dims n) 16) (floodR (dims n) (floodBits n)) C x μ true = 1 := by
    rw [← (corrExpW (dims n) (keyBox n) (cbdR (dims n) 16) (floodR (dims n) (floodBits n)) C x μ).tsum_coe, tsum_fintype, Fintype.sum_bool, add_comm]
  have hfin : corrExpW (dims n) (keyBox n) (cbdR (dims n) 16) (floodR (dims n) (floodBits n)) C x μ false ≠ ⊤ := PMF.apply_ne_top _ _
  calc 1 - ((2 : ℝ≥0∞) ^ n)⁻¹ ≤ 1 - corrExpW (dims n) (keyBox n) (cbdR (dims n) 16) (floodR (dims n) (floodBits n)) C x μ false :=
        tsub_le_tsub_left (corrExpW_false_le n C x hout μ) 1
    _ = corrExpW (dims n) (keyBox n) (cbdR (dims n) 16) (floodR (dims n) (floodBits n)) C x μ true := by rw [← hsum, ENNReal.add_sub_cancel_left hfin]

/-! ### Correctness -/

/-- The probability of decrypting `μ` in the PE experiment is that of `true` in `corrExpW`. -/
theorem decryptLaw_apply (D : Dims) (I : Impl PE.sig) (kb : KeyBoxes D) (χ χfl : PMF (Rg D))
    (hs : ImplSpec D kb predLen I χ χ χfl) (hd : DecSpec D predLen (I.machine .dec)) (x : Attribute w8) (C : List Bool)
    (hv : ValidC C) (hL : C.length ≤ predLen) (μ : Bool) :
    decryptLaw (univ w8) params I x C μ [μ] = corrExpW D kb χ χfl C x μ true := by
  rw [← decryptLaw_map D I kb χ χfl hs hd x C hv hL μ, PMF.map_apply, tsum_eq_single [μ]]
  · simp
  · intro l hl; simp [hl]


private theorem lift_correct (n : ℕ) (D : Dims) (I : Impl PE.sig) (kb : KeyBoxes D) (χ χfl : PMF (Rg D))
    (hs : ImplSpec D kb predLen I χ χ χfl) (hd : DecSpec D predLen (I.machine .dec))
    (h : ∀ C x, (Prog.progOf C).output x = false → ∀ μ, 1 - ((2:ℝ≥0∞)^n)⁻¹ ≤ corrExpW D kb χ χfl C x μ true) :
    Correct (univ w8) (familyParams n) (PublicHeader.impl (univ w8) params (familyParams n) I) := by
  apply PublicHeader.correct
  intro x C hC μ
  obtain ⟨hv, hout⟩ := (Prog.authorized_iff I hs.eval C x).mp hC
  set p := decryptLaw (univ w8) params I x C μ [μ]
  have he : 1 - ((2:ℝ≥0∞)^n)⁻¹ ≤ p := by
    rw [show p = corrExpW D kb χ χfl C x μ true from decryptLaw_apply D I kb χ χfl hs hd x C hv hv.le μ]
    exact h C x hout μ
  have hp : p ≤ 1 := PMF.coe_le_one _ _
  have hr := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hp) he
  have hi : ((2:ℝ≥0∞)^n)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
  rw [ENNReal.toReal_sub_of_le hi ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hr
  exact hr

theorem correct : Correct (univ w8) (familyParams n) (implementation n) := by
  unfold implementation
  exact lift_correct n (dims n) (internalImpl n) (keyBox n) (cbdR (dims n) 16) (floodR (dims n) (floodBits n))
    (impl_spec n) (dec_spec n) (corrExpW_true_ge n)

end AdvancedEncryption.ExpLUT.Asymptotic
