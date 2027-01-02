import PE.ExpLUT.RunLaws
import PE.ExpLUT.MP12.Finite
import PE.ExpLUT.GameHybrid
import PE.ExpLUT.Bounds.Loss
import CslibFrontier.Probability.PMF.Uniform

/-!
# The laws of the ExpLUT circuit in the attribute-hiding game

At `κ = t + 1`, the specifications of `PE.ExpLUT.Spec` (`SetupSpec`, `KeyGenSpec`, `EncSpec`,
`SimSpec`) give the laws `KLaws` of `PE.Utils.Game.AttributeHiding` for an implementation of `explut` and the
simulator `⟨explut, "Sim", κ⟩` (`laws_of_specs`), with

* the setup law `setupWG` (`setupLawU` with uniform-ish ring elements) and the simulator law
  `simWG` (`ctUU` with uniform-ish ring elements);
* the secret-dependent law `keySG` and its public reference `keyWI`. The statistical
  estimate is only needed for master keys in the support of the setup;
* the encryption law `encX` at the scheme's coin laws `χs`, `χe`, `χfl`.

The statistical distances of `advantage_le` at `dims Sw κ`:

* `close_setup`: `setupWG` is within `εunif (setupCount κ)` of the scheme's `setupLaw` with binary
  trapdoors (`closeTo_unifFamLaw`, `fam_close`);
* `close_sim`: `simWG` is within `εunif (simCount κ)` of the uniform ciphertext `ctU`;
* `flood_at`: the flooding hypothesis at `εflD` (`hflood_floodRing`, `cbd_short`);
* `counts_le`: `setupCount + redCount ≤ 2^{20 E + 7}` and `simCount ≤ 2^{20 E + 6}`, where
  `redCount = m_B + τ + 2 τ |J| + 1` counts the reduction's uniform-ish ring elements;
* `eventually_loss_le`: the loss `statLoss` at these distances is eventually at most `2^{-κ}`
  (`eventually_statLoss_le`).
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

open SigabaNeo.Probability

namespace AdvancedCryptography.ExpLUT.Hide

open AdvancedCryptography.PE.Game

open SigabaNeo.Primitives

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices Cslib Cslib.Probability AdvancedCryptography.PE
open AdvancedCryptography.PE.BranchingProgram Dim Samplers Arch Bounds
open scoped ENNReal

/-- The universe at `κ`. -/
abbrev UK (κ : ℕ) : Universe := Growing.univ κ

/-- The predicate class at `κ`. -/
abbrev PK (κ : ℕ) : FunctionClass (Growing.Attribute κ) Bool :=
  Growing.BranchingPrograms Sw Growing.width_pos κ

/-- The public Gaussian on the key equation, encoded as a secret key word. -/
noncomputable def keyWI : ∀ κ : ℕ, MPKt (Dk κ) κ → (PK κ).Desc → PMF Bits
  | 0 => fun _ _ => PMF.pure []
  | t + 1 => fun mpk F =>
    (MP12.publicKeyLaw Sw (t + 1) mpk
      (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t))).map
      (skWord (Dk (t + 1)) mpk)

/-- The real key law keeps the secret key as part of the setup outcome. -/
noncomputable def keySG : ∀ κ : ℕ, MPKt (Dk κ) κ × MSKt (Dk κ) κ → (PK κ).Desc → PMF Bits
  | 0 => fun _ _ => PMF.pure []
  | t + 1 => fun v F =>
    (MP12.realLaw (Dk (t + 1)) (MP12.level Sw (t + 1)) v.2
      (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t))).map
      (skWord (Dk (t + 1)) v.2.mpk)

/-- The setup law of the circuit. -/
noncomputable abbrev setupWG (κ : ℕ) : PMF (MPKt (Dk κ) κ × MSKt (Dk κ) κ) :=
  setupLawU (Dk κ) κ (unifRingLaw (Dk κ)) (χT Sw κ)

/-- The simulator's law of the circuit. -/
noncomputable abbrev simWG (κ : ℕ) (_ : MPKt (Dk κ) κ) : PMF (CTt (Dk κ) κ) :=
  ctUU (Dk κ) κ (unifRingLaw (Dk κ))

/-- The encryption law at `κ`. -/
noncomputable abbrev encWG (κ : ℕ) :
    MPKt (Dk κ) κ → Growing.Attribute κ → Bool → PMF (CTt (Dk κ) κ) :=
  encX (Wb := Wb (Dk κ)) (UK κ) (helperMap (Dk κ)) Sw (half (Dk κ)) (χs Sw κ) (χe Sw κ) (χfl Sw κ)
    (Predicate.attr : Growing.Attribute κ → Pos κ → ℕ) (msgR (Dk κ))

/-- The simulator of the submission. -/
noncomputable abbrev simG (κ : ℕ) : Program := prog κ "Sim"

/-- **The laws of `explut` at `κ = t + 1`**, from the specifications. -/
theorem laws_of_specs {impl : ℕ → AImpl} (himpl : IsExplut impl) (hs : SetupSpec)
    (hk : KeyGenSpec) (he : EncSpec) (hsim : SimSpec) (t : ℕ) :
    KLaws (UK (t + 1)) (PK (t + 1)) (impl (t + 1)) (simG (t + 1)) (pwOf (t + 1))
      (mpkWord (Dk (t + 1))) (mskWord (Dk (t + 1))) (ctWord (Dk (t + 1))) (setupWG (t + 1))
      (keySG (t + 1)) (encWG (t + 1)) (simWG (t + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [run_explut himpl]
    have e : (PredicateEncryption.sig PredicateEncryption.Alg.setup).name = "setup" := rfl
    have e2 : (PredicateEncryption.sig PredicateEncryption.Alg.setup).outputs.length = 2 := rfl
    simp only [e, e2]
    rw [hs (t + 1), _root_.PMF.map_comp]
    refine congrArg (fun f => _root_.PMF.map f _) (funext fun v => ?_)
    exact decodeTuple_encodeTuple [_, _]
  · intro v _
    change ∀ C : LayeredProgram (Symbol w8) Sw t, _
    intro C
    rw [run_explut himpl]
    have e : (PredicateEncryption.sig PredicateEncryption.Alg.keyGen).name = "keyGen" := rfl
    have e2 : (PredicateEncryption.sig PredicateEncryption.Alg.keyGen).outputs.length = 1 := rfl
    simp only [e, e2]
    refine (congrArg (_root_.PMF.map (decodeTuple 1)) (hk t v.2 C)).trans ?_
    exact map_decode_one _ (skWord (Dk (t + 1)) v.2.mpk)
  · intro v _ x μ
    rw [run_explut himpl]
    have e : (PredicateEncryption.sig PredicateEncryption.Alg.enc).name = "enc" := rfl
    have e2 : (PredicateEncryption.sig PredicateEncryption.Alg.enc).outputs.length = 1 := rfl
    simp only [e, e2]
    erw [he (t + 1) v.1 x μ]
    rw [_root_.PMF.map_comp]
    refine congrArg (fun f => _root_.PMF.map f _) (funext fun c => ?_)
    exact decodeTuple_encodeTuple [_]
  · intro v _
    exact hsim _ _

theorem keySG_close (t : ℕ) (v : MPKt (Dk (t + 1)) (t + 1) × MSKt (Dk (t + 1)) (t + 1))
    (hv : v ∈ (setupWG (t + 1)).support) (C : (PK (t + 1)).Desc) :
    CloseTo (keySG (t + 1) v C) (keyWI (t + 1) v.1 C) (MP12.finiteError (t + 1)) := by
  have hr := setupLawU_supp _ _ _ _ v hv
  obtain ⟨hm, _, _⟩ := mem_support_setupLaw hr
  simp only [keySG, keyWI, hm]
  exact (MP12.realLaw_spec Sw (t + 1) (Predicate.bp Growing.width_pos C) hr).2.map _

/-! ### The statistical distances -/

section Stat

variable (κ : ℕ)

/-- `n` independent copies of a law within `ε` of uniform are within `n ε` of uniform. -/
theorem fam_close {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : PMF α} {ε : ℝ≥0∞}
    (h : CloseTo U (PMF.uniformOfFintype α) ε) (ι : Type) [Fintype ι] [DecidableEq ι] :
    CloseTo (fam U ι) (PMF.uniformOfFintype (ι → α)) (Fintype.card ι * ε) := by
  have h' := closeTo_pi (fun _ : ι => U) (fun _ => PMF.uniformOfFintype α) (fun _ => ε) fun _ => h
  rw [Cslib.Probability.PMF.pi_uniformOfFintype] at h'
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h'

/-- The distance of one uniform-ish ring element at `κ`. -/
noncomputable abbrev e1 : ℝ≥0∞ := (Dk κ).N * ((2 : ℝ≥0∞) ^ (Dk κ).K)⁻¹

theorem unif_close : CloseTo (unifRingLaw (Dk κ)) (PMF.uniformOfFintype (Rg (Dk κ))) (e1 κ) :=
  closeTo_unifRingLaw (Dk κ)

/-- The cardinalities of the index types at `κ`. -/
noncomputable abbrev cW : ℕ := Fintype.card (Wb (Dk κ))
noncomputable abbrev cB : ℕ := Fintype.card (BCol (Wb (Dk κ)) (setting (Dk κ)).τ)
noncomputable abbrev cJ : ℕ := Fintype.card (Jh (Dk κ))
noncomputable abbrev cC : ℕ := Fintype.card (Col (setting (Dk κ)).τ)
noncomputable abbrev cD : ℕ := Fintype.card (Dig (setting (Dk κ)).τ)
noncomputable abbrev cb : ℕ := Fintype.card (Fin (setting (Dk κ)).b)

/-- The number of uniform ring elements of `Setup`. -/
noncomputable def setupCount : ℕ :=
  cW κ + (cB κ + (cJ κ * (2 * cC κ) + (κ * cC κ + (2 * cC κ + (κ * (cD κ * (2 * cC κ)) +
    (cb κ * (cD κ * (2 * cC κ)) + 2))))))

/-- The number of uniform ring elements of the simulator's ciphertext. -/
noncomputable def simCount : ℕ :=
  cB κ + (cJ κ * cC κ + (1 + (κ * cC κ + (cC κ + (κ * (cD κ * cC κ) + cb κ * (cD κ * cC κ))))))

/-- The number of uniform ring elements the reduction `red` draws (`B⁽²⁾`, `H⁽²⁾`, `d₂`). -/
noncomputable def redCount : ℕ := cB κ + (cJ κ * cC κ + 1)

/-- **The circuit's setup law is close to the scheme's** with binary trapdoors. -/
theorem close_setup :
    CloseTo (setupWG κ) (setup0 (S := setting (Dk κ)) (Wb := Wb (Dk κ)) (J := Jh (Dk κ))
      (Pos := Pos κ)) (εunif Sw κ (setupCount κ)) := by
  have hU := unif_close κ
  have hC := fam_close hU (Col (setting (Dk κ)).τ)
  have hM := fam_close hC (Fin 2)
  have hD := fam_close hM (Dig (setting (Dk κ)).τ)
  have h : CloseTo (setupCoinsLawU (Dk κ) κ (unifRingLaw (Dk κ)) (χT Sw κ))
      (setupCoinsLaw (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ)) (Pos κ) bitLaw)
      (Fintype.card (Wb (Dk κ)) * e1 κ + (0 + (Fintype.card (BCol (Wb (Dk κ)) (setting (Dk κ)).τ) *
        e1 κ + (Fintype.card (Jh (Dk κ)) * (Fintype.card (Fin 2) * (Fintype.card
        (Col (setting (Dk κ)).τ) * e1 κ)) + (Fintype.card (Pos κ) * (Fintype.card
        (Col (setting (Dk κ)).τ) * e1 κ) + (Fintype.card (Fin 2) * (Fintype.card
        (Col (setting (Dk κ)).τ) * e1 κ) + (Fintype.card (Pos κ) * (Fintype.card
        (Dig (setting (Dk κ)).τ) * (Fintype.card (Fin 2) * (Fintype.card (Col (setting (Dk κ)).τ) *
        e1 κ))) + (Fintype.card (Fin (setting (Dk κ)).b) * (Fintype.card (Dig (setting (Dk κ)).τ) *
        (Fintype.card (Fin 2) * (Fintype.card (Col (setting (Dk κ)).τ) * e1 κ))) +
        Fintype.card (Fin 2) * e1 κ)))))))) :=
    (fam_close hU (Wb (Dk κ))).bind fun _ _ =>
      (CloseTo.refl _).bind fun _ _ =>
      (fam_close hU _).bind fun _ _ =>
      (fam_close hM (Jh (Dk κ))).bind fun _ _ =>
      (fam_close hC (Pos κ)).bind fun _ _ =>
      hM.bind fun _ _ =>
      (fam_close hD (Pos κ)).bind fun _ _ =>
      (fam_close hD (Fin (setting (Dk κ)).b)).bind fun _ _ =>
      (fam_close hU (Fin 2)).map _
  refine (h.map setup).mono (le_of_eq ?_)
  simp only [εunif, setupCount, e1, cW, cB, cJ, cC, cD, cb, Fintype.card_fin]
  push_cast
  ring

/-- **The circuit's simulator law is close to the uniform ciphertext.** -/
theorem close_sim :
    CloseTo (ctUU (Dk κ) κ (unifRingLaw (Dk κ)))
      (ctU (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ)) (Pos κ)) (εunif Sw κ (simCount κ)) := by
  have hU := unif_close κ
  have hC := fam_close hU (Col (setting (Dk κ)).τ)
  have hD := fam_close hC (Dig (setting (Dk κ)).τ)
  have h : CloseTo (ctUU (Dk κ) κ (unifRingLaw (Dk κ)))
      (ctU (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ)) (Pos κ))
      (Fintype.card (BCol (Wb (Dk κ)) (setting (Dk κ)).τ) * e1 κ + (Fintype.card (Jh (Dk κ)) *
        (Fintype.card (Col (setting (Dk κ)).τ) * e1 κ) + (e1 κ + (Fintype.card (Pos κ) *
        (Fintype.card (Col (setting (Dk κ)).τ) * e1 κ) + (Fintype.card (Col (setting (Dk κ)).τ) *
        e1 κ + (Fintype.card (Pos κ) * (Fintype.card (Dig (setting (Dk κ)).τ) *
        (Fintype.card (Col (setting (Dk κ)).τ) * e1 κ)) + Fintype.card (Fin (setting (Dk κ)).b) *
        (Fintype.card (Dig (setting (Dk κ)).τ) * (Fintype.card (Col (setting (Dk κ)).τ) *
        e1 κ)))))))) :=
    (fam_close hU _).bind fun _ _ =>
      (fam_close hC (Jh (Dk κ))).bind fun _ _ =>
      hU.bind fun _ _ =>
      (fam_close hC (Pos κ)).bind fun _ _ =>
      hC.bind fun _ _ =>
      (fam_close hD (Pos κ)).bind fun _ _ =>
      (fam_close hD (Fin (setting (Dk κ)).b)).map _
  refine h.mono (le_of_eq ?_)
  simp only [εunif, simCount, e1, cB, cJ, cC, cD, cb, Fintype.card_fin]
  push_cast
  ring

/-- **The flooding hypothesis** at `dims Sw κ`, at the distance `εflD`. -/
theorem flood_at :
    ∀ eb ∈ (iidLaw (χe Sw κ) (BCol (Wb (Dk κ)) (setting (Dk κ)).τ)).support,
      ∀ zr : PrI (setting (Dk κ)) (Pos κ) → Wb (Dk κ) → Bool,
        CloseTo ((floodLaw (setting (Dk κ)) (Pos κ) (χfl Sw κ)).map (· + floodShift eb zr))
          (floodLaw (setting (Dk κ)) (Pos κ) (χfl Sw κ)) (εflD Sw κ) := by
  intro eb heb zr
  have h := hflood_floodRing (S := setting (Dk κ)) (Pos := Pos κ) (Wb := Wb (Dk κ))
    (normD (Dk κ)) (normD_nrm _) (2 ^ floodBits Sw κ) (χ := χe Sw κ) (Bχ := 16)
    (cbd_short Sw κ) eb heb zr
  unfold εflD χfl
  convert h using 1

theorem card_cB : cB κ = (Dk κ).mb + (Dk κ).K := by
  rw [cB, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; simp
theorem card_cJ : cJ κ = (Dk κ).b * 2 := by
  rw [cJ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
theorem card_cC : cC κ = 2 * (Dk κ).K := by
  rw [cC, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; simp
theorem card_cD : cD κ = 2 * (2 * (Dk κ).K) * (Dk κ).K := by
  rw [cD, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin]; simp only [setting_τ]; ring
theorem card_cb : cb κ = (Dk κ).b := by
  rw [cb, Fintype.card_fin]; simp
theorem card_cW : cW κ = (Dk κ).mb := by
  rw [cW, Fintype.card_fin]

theorem εunif_add (a b : ℕ) : εunif Sw κ a + εunif Sw κ b = εunif Sw κ (a + b) := by
  simp only [εunif]; push_cast; ring

/-! ### The counts are at most `2^{20 E + 6}` -/

private theorem poly_le {Y : ℕ} (hY : 1 ≤ Y) :
    32 * Y ^ 4 + 10 * Y ^ 2 + 7 * Y + 2 ≤ 64 * Y ^ 4 := by
  have h1 : Y ≤ Y ^ 4 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by norm_num)
  have h2 : Y ^ 2 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by norm_num)
  have h0 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY
  omega

theorem canon_le {mb K b k Y : ℕ} (hY : 1 ≤ Y) (h1 : mb ≤ Y) (h2 : K ≤ Y) (h3 : b ≤ Y)
    (h4 : k ≤ Y) :
    mb + (mb + K) + 8 * b * K + 2 * k * K + 4 * K + 16 * k * K ^ 3 + 16 * b * K ^ 3 + 2 ≤
      64 * Y ^ 4 := by
  calc mb + (mb + K) + 8 * b * K + 2 * k * K + 4 * K + 16 * k * K ^ 3 + 16 * b * K ^ 3 + 2 ≤
        Y + (Y + Y) + 8 * Y * Y + 2 * Y * Y + 4 * Y + 16 * Y * Y ^ 3 + 16 * Y * Y ^ 3 + 2 := by
        gcongr
    _ = 32 * Y ^ 4 + 10 * Y ^ 2 + 7 * Y + 2 := by ring
    _ ≤ 64 * Y ^ 4 := poly_le hY

/-- The three counts are at most the canonical polynomial. -/
theorem counts_le :
    setupCount κ + redCount κ ≤ 2 * (64 * (2 ^ (5 * E Sw κ)) ^ 4) ∧
      simCount κ ≤ 64 * (2 ^ (5 * E Sw κ)) ^ 4 := by
  have hY : 1 ≤ 2 ^ (5 * E Sw κ) := Nat.one_le_two_pow
  have hmb : (Dk κ).mb ≤ 2 ^ (5 * E Sw κ) := mb_le Sw κ
  have hK : (Dk κ).K ≤ 2 ^ (5 * E Sw κ) :=
    (K_le Sw κ).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : (Dk κ).b ≤ 2 ^ (5 * E Sw κ) :=
    (addr_le_pow Sw κ).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hk : κ ≤ 2 ^ (5 * E Sw κ) :=
    (kappa_le Sw κ).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have c := canon_le hY hmb hK hb hk
  have es : setupCount κ = (Dk κ).mb + ((Dk κ).mb + (Dk κ).K) + 8 * (Dk κ).b * (Dk κ).K +
      2 * κ * (Dk κ).K + 4 * (Dk κ).K + 16 * κ * (Dk κ).K ^ 3 + 16 * (Dk κ).b * (Dk κ).K ^ 3 + 2 := by
    simp only [setupCount, card_cW, card_cB, card_cJ, card_cC, card_cD, card_cb]
    ring
  have er : redCount κ = (Dk κ).mb + (Dk κ).K + 4 * (Dk κ).b * (Dk κ).K + 1 := by
    simp only [redCount, card_cB, card_cJ, card_cC]
    ring
  have eu : simCount κ = (Dk κ).mb + (Dk κ).K + 4 * (Dk κ).b * (Dk κ).K + 1 + 2 * κ * (Dk κ).K +
      2 * (Dk κ).K + 8 * κ * (Dk κ).K ^ 3 + 8 * (Dk κ).b * (Dk κ).K ^ 3 := by
    simp only [simCount, card_cB, card_cJ, card_cC, card_cD, card_cb]
    ring
  have p1 := Nat.zero_le ((Dk κ).b * (Dk κ).K)
  have p2 := Nat.zero_le (κ * (Dk κ).K)
  have p3 := Nat.zero_le (κ * (Dk κ).K ^ 3)
  have p4 := Nat.zero_le ((Dk κ).b * (Dk κ).K ^ 3)
  have p5 := Nat.zero_le ((Dk κ).K)
  have p6 := Nat.zero_le ((Dk κ).mb)
  refine ⟨?_, ?_⟩
  · rw [es, er]; linarith
  · rw [eu]; linarith

/-- **The statistical loss is eventually at most `2^{−κ}`**, with the setup and reduction distances
together, the simulator's distance and the flooding distance at `dims Sw κ`. -/
theorem eventually_loss_le :
    ∀ᶠ κ in Filter.atTop,
      statLoss (S := setting (Dk κ)) (Wb := Wb (Dk κ)) (Pos := Pos κ)
          (εunif Sw κ (setupCount κ) + εunif Sw κ (redCount κ)) (εunif Sw κ (simCount κ))
          (εflD Sw κ) ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
  have h := eventually_statLoss_le Sw (fun κ => setupCount κ + redCount κ) simCount
    (fun κ => 20 * E Sw κ + 7) (Filter.Eventually.of_forall fun κ => by
      obtain ⟨h1, h2⟩ := counts_le κ
      have e : 2 * (64 * (2 ^ (5 * E Sw κ)) ^ 4) = 2 ^ (20 * E Sw κ + 7) := by
        rw [← pow_mul, pow_add]; ring_nf
      refine ⟨h1.trans e.le, h2.trans (le_trans (by omega) e.le), ?_⟩
      have := E_le_unit Sw κ
      have := sixteen_le_unit Sw κ
      nlinarith)
  filter_upwards [h] with κ hκ
  rwa [εunif_add]

end Stat

end AdvancedCryptography.ExpLUT.Hide
