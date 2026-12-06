import PE.Impl.RingBTVW.FamilyImplementation
import PE.Impl.RingBTVW.FamilyHybrid
import PE.Impl.RingBTVW.Prog.SetupL
import PE.Impl.RingBTVW.Prog.AuthBPX
import PE.Impl.RingBTVW.Prog.ShellsBP
import PE.Impl.RingBTVW.Prog.Comps
import PE.Impl.RingBTVW.Prog.Decode

/-! # The three compiled challenges on the growing parameter family -/

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices SigabaNeo.Tape SigabaNeo.Tape.XProg
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram AdvancedEncryption.PE.Generic
open AdvancedEncryption.RingBTVW.Prog Cslib

variable (n : ℕ)

private noncomputable abbrev hk := digit_capacity n
private noncomputable abbrev cfg := config n

noncomputable abbrev setupCode (p : XProg 7) : XProg 256 := liftP two54 (dropHead p)
noncomputable abbrev keyCode (q : XProg 82) : XProg 256 :=
  keyPF (hk n) (cfg n) q eF (frontBP (cfg n).L) (tailB (stream n)) (keyCfg n)

/-- The top length of each scratch tape is zero at a component boundary. -/
private def Clean (p : XProg 256) := ∀ a b, ∃ L, lenBoundT p (io2 (R := 254) a b 0) ≤ io2 L 0 0

private theorem clean_setup (p : XProg 7) : Clean (setupCode p) := fun a b =>
  ⟨_, lenBoundT_liftP_le two54 _ (len_dropHead p a b _ le_rfl)⟩

private theorem clean_key (p : XProg 82) : Clean (keyCode n p) := by
  intro a b
  let ℓ := io2 (R := 254) a b 0
  let mid := lenBoundT (branchB (hk n) (cfg n) (tailB (stream n)) (keyCfg n))
    (lenBoundT (frame eF (frontBP (cfg n).L)) (lenBoundT (frame eSd p) ℓ))
  refine ⟨mid 0, fun t => (lenBoundT_clearL_le clrAll mid t).trans ?_⟩
  by_cases ht : t = 0
  · subst t; simp [mem_clrAll, io2]
  · simp [mem_clrAll, ht]

section Steps

variable {I J : Type} [Nonempty I] {iLen jLen : ℕ}
variable (iEnc : FixedEnc I iLen) (jEnc : FixedEnc J jLen) (setupJ : PUniv.Attr → PMF J)
variable (v : I → J → PK (hk n) (cfg n) × CT (hk n) (cfg n)) (sd : I → J → SimData (hk n) (cfg n))

private noncomputable abbrev hdr := puCodes (iEnc.prod jEnc)

private noncomputable abbrev packed := spPack (stOf iEnc setupJ) v sd

structure Stage where
  setup : XProg 7
  pub : XProg 256
  keyInput : XProg 82
  challenge : XProg 256
  setupWF : setup.WF
  pubWF : pub.WF
  challengeWF : challenge.WF
  inputSpec : SdSpec (hk n) (cfg n) keyInput (iEnc.prod jEnc).enc (fun p => sd p.1 p.2) (fun _ => True)
  setupLaw : ∀ i x, setup.law (io2 (R := 5) (iEnc.enc i) (PUniv.encAttr x) []) =
    (setupJ x).map fun σ => io2 (R := 5) ((iEnc.prod jEnc).enc (i,σ)) [] []
  pubLaw : ∀ p, pub.law (io2 (R := 254) ((iEnc.prod jEnc).enc p) [] []) =
    PMF.pure (io2 (R := 254) ((packed n iEnc setupJ v sd).pub p) [] [])
  challengeLaw : ∀ p μ, challenge.law (io2 (R := 254) ((iEnc.prod jEnc).enc p) (PUniv.encMsg μ) []) =
    ((packed n iEnc setupJ v sd).chal p μ).map fun ct => io2 (R := 254) ct [] []
  cleanPub : Clean pub
  cleanChallenge : Clean challenge

variable {n iEnc jEnc setupJ v sd}
variable (s : Stage n iEnc jEnc setupJ v sd)

noncomputable def Stage.comps :
    Comps 254 (hdr iEnc jEnc) (packed n iEnc setupJ v sd)
      (setupPack (instOf iEnc) fun _ => setupJ) (IWof iEnc) (fun _ => True) where
  setupP := setupCode s.setup
  pubP := s.pub
  keyP := keyCode n s.keyInput
  authP := authBPX
  chalP := s.challenge
  wf_setup := wf_dropHead s.setupWF
  wf_pub := s.pubWF
  wf_key := wf_keyPF s.inputSpec.wf eF (frontSpec_frontBP (cfg n).L).wf (wfSpec_tailB (stream_spec n)).wf _
  wf_auth := wf_authBPX
  wf_chal := s.challengeWF
  law_setup w x hw := by
    obtain ⟨i, rfl⟩ := hw
    rw [setupPack, PMF.map_comp, instOf_cons]
    exact law_liftP_map _ (law_dropHead _ _ _ (s.setupLaw i x))
  ok_setup _ _ _ _ _ := trivial
  law_pub p _ := s.pubLaw p
  law_key p C _ := law_keyP_spPack _ v sd s.inputSpec frEmb_eF (frontSpec_frontBP (cfg n).L)
    (wfSpec_tailB (stream_spec n)) _ (keyCfg_valid n) p trivial C
  law_auth C x := (authSpec_authBPX (hk n) (cfg n)).law C x
  law_chal p μ _ := s.challengeLaw p μ

/-- Use the computed output bound on tape zero. Clearing of the scratch tapes is verified
by the component proofs independently of the magnitude of that bound. -/
private theorem clean_bound {p : XProg 256} (h : Clean p) (a b : ℕ) :
    lenBoundT p (io2 (R := 254) a b 0) ≤ io2 (lenBoundT p (io2 (R := 254) a b 0) 0) 0 0 := by
  obtain ⟨_, h⟩ := h a b
  intro t
  by_cases ht : t = 0
  · subst t; rfl
  · simpa [io2, show t.val ≠ 0 from fun h => ht (Fin.ext h)] using h t

noncomputable def Stage.bounds : CompBoundsP s.comps (cfg n).L (iLen+1) where
  Ssig := _
  Lp := _
  Lk := _
  La := 1
  Lc := _
  len_setup := clean_bound (clean_setup s.setup) _ _
  len_pub := clean_bound s.cleanPub _ _
  len_key := clean_bound (clean_key n s.keyInput) _ _
  len_auth := (authSpec_authBPX (hk n) (cfg n)).len bpLen_le le_rfl
  len_chal := clean_bound s.cleanChallenge _ _

private noncomputable def answerBound (n : ℕ) := fixLen (pkEnc (hk n) (cfg n)) +
  fixLen (skEnc (hk n) (cfg n)) + fixLen (ctEnc (hk n) (cfg n))

noncomputable def Stage.bundle : Bundle (hk n) (cfg n) iEnc setupJ v sd where
  R := 254
  nS := iLen+jLen
  sig := iEnc.prod jEnc
  st := stOf iEnc setupJ
  inst := instOf iEnc
  IW := IWof iEnc
  Ok := fun _ => True
  cs := s.comps
  W := iLen+1
  cb := s.bounds
  L := answerBound n
  hpubL p _ := by change ((pkEnc _ _).enc _).length ≤ _; rw [length_enc_fixLen]; unfold answerBound; omega
  hkeyL p C _ _ sk hsk := by
    change sk ∈ (KGsim (sd p.1 p.2) C).support at hsk
    unfold KGsim at hsk
    split_ifs at hsk
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hsk
      rw [length_enc_fixLen]; unfold answerBound; omega
    · rw [PMF.mem_support_pure_iff] at hsk; subst sk; rw [length_enc_fixLen]; unfold answerBound; omega
  hchalL p μ _ ct hct := by
    change ct ∈ (PMF.pure ((ctEnc _ _).enc _)).support at hct
    rw [PMF.mem_support_pure_iff] at hct; subst ct
    rw [length_enc_fixLen]; unfold answerBound; omega
  hinv := instOf_cons iEnc
  hIW i := ⟨⟨i,rfl⟩, by rw [List.length_cons, iEnc.length]⟩

end Steps


noncomputable def stage3 : Stage n (inst3Enc (N := degree n) (K := modulusBits n) (k := digits n)) (sec3Enc (hk n) (cfg n))
    (setup3 (hk n) (cfg n)) (view3 (hk n) (cfg n)) (sd3 (hk n) (cfg n)) where
  setup := setup3P (hk n) (cfg n) (sampler n).P
  pub := pub3L (hk n) (cfg n)
  challenge := chal3L (hk n) (cfg n)
  keyInput := sd3P (hk n) (cfg n)
  setupWF := wf_setup3P _ _ _ (sampler n).wf (sampler n).pres6
  pubWF := wf_pub3L _ _
  challengeWF := wf_chal3L _ _
  inputSpec := sdSpec3 _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  setupLaw := law_setup3P _ _ _ (sampler n).law (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  pubLaw := law_pub3L _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) _
  challengeLaw := law_chal3L _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) _
  cleanPub a b := ⟨_, len_pub3L _ _ a b⟩
  cleanChallenge a b := ⟨_, len_chal3L _ _ a b⟩

noncomputable def stage5 : Stage n (inst5Enc (N := degree n) (K := modulusBits n) (k := digits n) (cfg n).d) (sec5Enc (hk n) (cfg n))
    (setup5 (hk n) (cfg n)) (view5 (hk n) (cfg n)) (sd5 (hk n) (cfg n)) where
  setup := setup5P (hk n) (cfg n)
  pub := pub5L (hk n) (cfg n)
  challenge := chal5L (hk n) (cfg n)
  keyInput := sd5P (hk n) (cfg n)
  setupWF := wf_setup5P _ _
  pubWF := wf_pub5L _ _
  challengeWF := wf_chal5L _ _
  inputSpec := sdSpec5 _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  setupLaw := law_setup5P _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  pubLaw := law_pub5L _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) _
  challengeLaw := law_chal5L _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) _
  cleanPub a b := ⟨_, len_pub5L _ _ a b⟩
  cleanChallenge a b := ⟨_, len_chal5L _ _ a b⟩

noncomputable def stageI : Stage n (inst3Enc (N := degree n) (K := modulusBits n) (k := digits n)) (secIEnc (hk n) (cfg n))
    (setupI (hk n) (cfg n)) (viewI (hk n) (cfg n)) (sdI (hk n) (cfg n)) where
  setup := setupIP (hk n) (cfg n) (sampler n).P
  pub := pubIL (hk n) (cfg n)
  challenge := chalIL2 (hk n) (cfg n)
  keyInput := sdIP (hk n) (cfg n)
  setupWF := wf_setupIP _ _ _ (sampler n).wf (sampler n).pres6
  pubWF := wf_pubIL _ _
  challengeWF := wf_chalIL2 _ _
  inputSpec := sdSpecI _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  setupLaw := law_setupIP _ _ _ (sampler n).law (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  pubLaw := law_pubIL _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) _
  challengeLaw := law_chalIL2 _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) _
  cleanPub a b := ⟨_, len_pubIL _ _ a b⟩
  cleanChallenge a b := ⟨_, len_chalIL2 _ _ a b⟩

/-- The measured majorant uses the compiled setup, response and decoding machines of all three
hybrids. The initial one makes it strictly positive at every index. -/
noncomputable def reductionCost (n : ℕ) : ℕ :=
  1 + (stage3 n).bundle.const (dec3M (degree n) (modulusBits n) (digits n)) +
    (stage5 n).bundle.const (dec5M (degree n) (modulusBits n) (digits n) (columns n)) +
    (stageI n).bundle.const (dec3M (degree n) (modulusBits n) (digits n))

theorem hiding_of_budget {t : Growth} (cost : CostLe reductionCost t) (ht : t < Growth.linearExponent)
    (h3 : (premise .three).Holds) (h5 : (premise .five).Holds) :
    ∀ᶠ n : ℕ in Filter.atTop, AttributeHiding (univ w8) (familyParams n) (publicImplementation n) := by
  filter_upwards [finite_budget _ h3, finite_budget _ h5, quadratic_budget cost ht,
    PublicHeader.eventually_header_budget] with n hard3 hard5 budget header
  apply (Relaxed.attributeHiding_iff _).mpr
  apply PublicHeader.attributeHiding (bits := 2*n)
  · have h := attributeHiding_of_comps_rlwe (ms := machines n) (bits := 2*n)
      (decomp_ok n) (realCovered n) le_rfl (simCovered n) (flood n)
      (statTerm_ne_top_of_le (statistical n)) (statistical_loss n) (.cbd 16) rfl
      (stage3 n).bundle (stage5 n).bundle (stageI n).bundle (7*n) (reductionCost n)
    apply h _ _ _ _ budget hard3 hard5
    · exact_mod_cast (show 0 < reductionCost n by unfold reductionCost; omega)
    · exact_mod_cast (show _ ≤ reductionCost n from (Nat.le_add_left _ 1).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    · exact_mod_cast (show _ ≤ reductionCost n from (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    · exact_mod_cast (show _ ≤ reductionCost n from Nat.le_add_left _ _)
  · change 2^n * fixFactor (paramsWord bpUniverse (familyParams n)).length ≤ 2^(2*n)
    rwa [length_familyParamsWord_bp]

end AdvancedEncryption.RingBTVW.Family
