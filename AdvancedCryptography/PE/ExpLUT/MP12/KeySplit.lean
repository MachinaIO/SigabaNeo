import PE.ExpLUT.MP12.KeyLoss
import PE.ExpLUT.MP12.KeyGame

/-!
# Attribute hiding with statistically simulated keys

The reduction of `PE.ExpLUT.Hiding` for an implementation and a reduction whose keys are drawn by
samplers that read a trapdoor, each within `2^{-64 κ}` per query of a common ideal law `keyW` of
the public key and the predicate.

* **The keys of the game**: `keyGen` has a law `keyS (mpk, msk) C` of the whole secret (`KLaws` of
  `PE.Utils.Game.AttributeHiding`), within `εg` of `keyW mpk C` on the support of the setup.
* **The keys of the reduction**: an unauthorized key query is answered with a law
  `keyR inst (x, cs) C` of the instance, the selected attribute and the selection coins
  (`Red.specK`, `Red.simInstK`, `Red.RealizesK`), within `εr` of `keyW mpk C` at the public key
  `mpk` of the view `Red.view inst (x, cs)`, for the coins in the support and the predicates that
  do not authorize `x`. A key law of the public key of the view is the case `Red.specC`
  (`Red.viewKey`). Authorized queries are never sampled (`Red.oracleR`).

Then:

* `simInstK_close`: the run the reduction realizes is within `A.cost · εr` of `Red.simInstC` at
  `keyW`; `simInstC_eqW`: which is the experiment `gameIW` at `Hide.redU`, for every `keyW`;
* `advantage_le_circuit`: the advantage of an adversary admissible in both worlds is at most
  `lossK κ + 2 · A.cost · εg + 2 · A.cost · εr` plus the gap of a circuit realizing `Red.simInstK`
  between a real and a uniform circular Ring-LWE instance;
* `split_key`: `Split` at the loss `keyLossK κ = lossK κ + 2^{-κ} + 2^{-κ}` for
  `εg, εr ≤ 2^{-64 κ}` and the budget `2^κ`;
* `EfficientK`, `efficientK_of_cost`: the efficiency hypothesis for a family of circuits realizing
  `Red.simInstK`, from a polynomial cost bound (`Red.efficient_of_cost`);
* `secure_key`, `attributeHiding_key`: the requirement `attributeHiding` at `growth(2 ^ κ)` from
  circular Ring-LWE at the regime `Regime.regime Sw` hard at `powTarget 28`, as in `Hide.secure`.
-/

set_option linter.unusedSectionVars false

namespace AdvancedCryptography.ExpLUT.MP12

open AdvancedCryptography.PE.Game

open SigabaNeo.Primitives

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices Cslib Cslib.Probability AdvancedCryptography.PE
  Filter
open AdvancedCryptography.PE.BranchingProgram Dim Samplers Arch Bounds Hide
open scoped ENNReal

noncomputable section

/-! ### The keys of the reduction replaced by the ideal keys -/

section Target

variable (S κ : ℕ) (hS : 0 < S)

/-- **The keys of the reduction replaced by the ideal keys**: if the law `keyR inst (x, cs) C` of
the reduction's sampler is within `εK` of the law `keyW mpk C` at the public key of the view, for
the selection coins in the support and the predicates that do not authorize `x`, the run the
reduction realizes is within `A.cost · εK` of `Red.simInstC` at `keyW`. -/
theorem simInstK_close
    {keyR : Red.KeyR S κ hS}
    {keyW : MPKt (dims S κ) κ → (Red.PC S κ hS).Desc → PMF (List Bool)}
    (A : Program 3) (inst : Bridge.CInst (dims S κ)) {εK : ℝ≥0∞}
    (hK : ∀ x, ∀ cs ∈ (BitString.uniformList (Red.selCoins S κ)).support, ∀ Cd,
      (Red.PC S κ hS).eval Cd x = false →
        CloseTo (keyR inst (x, cs) Cd) (keyW (Red.view S κ inst (x, cs)).1 Cd) εK) :
    CloseTo (Red.simInstK S κ hS keyR A inst) (Red.simInstC S κ hS keyW A inst) (A.cost * εK) := by
  have hax : ∀ (kr : Red.KeyR S κ hS) x,
      ∀ σ ∈ ((Red.specK S κ hS kr inst).setup x).support, Prod.fst σ = x := by
    intro kr x σ hσ
    simp only [Red.specK, PMF.support_map, Set.mem_image] at hσ
    obtain ⟨cs, -, rfl⟩ := hσ; rfl
  have haxK := hax keyR
  have haxC := hax (Red.viewKey S κ hS keyW)
  unfold Red.simInstC Red.simInstK
  rw [runWith_oracleR (Red.specK S κ hS keyR inst) Prod.fst haxK,
    runWith_oracleR (Red.specC S κ hS keyW inst) Prod.fst haxC]
  refine ((Generic.closeTo_runWith_key_mask (Red.specK S κ hS keyR inst)
    (Red.specC S κ hS keyW inst) rfl rfl rfl rfl Prod.fst haxK (fun x σ hσ C hC => ?_)
    (Generic.keyBounded_runOracle A _)).map Generic.obs).map _
  simp only [Red.specK, PMF.support_map, Set.mem_image] at hσ
  obtain ⟨cs, hcs, rfl⟩ := hσ
  show CloseTo (keyOf (Growing.univ κ) (Red.PC S κ hS) (keyR inst) (x, cs) C)
    (keyOf (Growing.univ κ) (Red.PC S κ hS) keyW (Red.view S κ inst (x, cs)).1 C) εK
  exact keyOf_close (Growing.univ κ) (Red.PC S κ hS) (hK x cs hcs) C hC

end Target

/-! ### The experiment at the reduction's view, for any public key law -/

/-- The experiment `gameV` against `A` on the instance `inst`, through `Hide.redU`, with the key
law `keyW` of the public key. The reference law is `Hide.keyWI κ`. -/
abbrev gameIW (κ : ℕ) (keyW : MPKt (Dk κ) κ → (PK κ).Desc → PMF Bits) (A : Program 3)
    (inst : Bridge.CInst (Dk κ)) :=
  gameV (UK κ) (half (Dk κ)) (msgR (Dk κ)) (mpkWord (Dk κ)) (ctWord (Dk κ))
    (keyOf (UK κ) (PK κ) keyW) (authOf (UK κ) (PK κ)) (A.runOracle (pwOf κ))
    fun x => redU κ (Predicate.attr x) inst

/-- `Red.simInstC` is the experiment at `redU` for any public key law. -/
theorem simInstC_eqW (κ : ℕ) (keyW : MPKt (Dk κ) κ → (PK κ).Desc → PMF Bits) (A : Program 3)
    (inst : Bridge.CInst (Dk κ)) :
    Red.simInstC Sw κ Growing.width_pos keyW A inst =
      (gameIW κ keyW A inst).map (outWord (UK κ)) := by
  have h1 := runWith_oracleR (Red.specC Sw κ Growing.width_pos keyW inst) Prod.fst
    (fun x σ hσ => by
      simp only [Red.specK, PMF.support_map, Set.mem_image] at hσ
      obtain ⟨cs, -, rfl⟩ := hσ; rfl) (A.runOracle (pwOf κ))
  unfold Red.simInstC Red.simInstK gameIW gameV
  rw [h1]
  have hspec : (Red.specC Sw κ Growing.width_pos keyW inst).mask Prod.fst =
      (specV (UK κ) (half (Dk κ)) (msgR (Dk κ)) (mpkWord (Dk κ)) (ctWord (Dk κ))
        (keyOf (UK κ) (PK κ) keyW) (authOf (UK κ) (PK κ))
        fun x => redU κ (Predicate.attr x) inst).comap
        (fun σ => (σ.1, Red.view Sw κ inst σ))
        (Red.specC Sw κ Growing.width_pos keyW inst).setup :=
    rfl
  have h2 := Generic.runWith_comap (specV (UK κ) (half (Dk κ)) (msgR (Dk κ)) (mpkWord (Dk κ))
      (ctWord (Dk κ)) (keyOf (UK κ) (PK κ) keyW) (authOf (UK κ) (PK κ))
      fun x => redU κ (Predicate.attr x) inst) (fun σ => (σ.1, Red.view Sw κ inst σ))
    (A.runOracle (pwOf κ)) (Red.specC Sw κ Growing.width_pos keyW inst).setup (fun x => by
      simp only [Red.specK, specV, redU, PMF.map_comp]
      rfl)
  rw [hspec, ← h2]
  simp only [PMF.map_comp]
  rfl

/-- The experiment with the key law `keyW` on an instance drawn from `D`, through `redU`. -/
abbrev onRedU (κ : ℕ) (keyW : MPKt (Dk κ) κ → (PK κ).Desc → PMF Bits) (A : Program 3)
    (D : PMF (Bridge.CInst (Dk κ))) :=
  onInst (UK κ) (PK κ) (pwOf κ) (mpkWord (Dk κ)) (ctWord (Dk κ)) keyW (half (Dk κ)) (msgR (Dk κ))
    A D fun x inst => redU κ (Predicate.attr x) inst

/-- **The acceptance of the run the reduction realizes**, on an instance drawn from `D`, is within
`A.cost · εr` of the guess of the experiment with the ideal key law `keyW` at `redU`. -/
theorem acc_simInstK_close (κ : ℕ) {keyW : MPKt (Dk κ) κ → (PK κ).Desc → PMF Bits}
    {keyR : Bridge.CInst (Dk κ) → Growing.Attribute κ × List Bool → (PK κ).Desc → PMF Bits}
    (A : Program 3) {εr : ℝ≥0∞} (hεr : εr ≠ ⊤)
    (hKr : ∀ inst x, ∀ cs ∈ (BitString.uniformList (Red.selCoins Sw κ)).support, ∀ C,
      (PK κ).eval C x = false →
        CloseTo (keyR inst (x, cs) C) (keyW (Red.view Sw κ inst (x, cs)).1 C) εr)
    (D : PMF (Bridge.CInst (Dk κ))) :
    |prob (D.bind fun inst => Red.simInstK Sw κ Growing.width_pos keyR A inst) accepts -
        prob (onRedU κ keyW A D) (guessOf (UK κ))| ≤ ((A.cost : ℝ≥0∞) * εr).toReal := by
  have hacc : prob (D.bind fun inst => Red.simInstC Sw κ Growing.width_pos keyW A inst) accepts =
      prob (onRedU κ keyW A D) (guessOf (UK κ)) := by
    simp only [simInstC_eqW]
    rw [← PMF.map_bind, prob_map]
    exact congrArg _ (funext fun o => accepts_outWord (UK κ) o)
  rw [← hacc]
  exact abs_prob_sub_le (CloseTo.bind_right D fun inst _ =>
      simInstK_close Sw κ Growing.width_pos A inst (hKr inst))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hεr) accepts

/-! ### The reduction at one index -/

section Index

variable (κ : ℕ) {impl : AImpl} {E : Ext}
  {keyS : MPKt (Dk κ) κ × MSKt (Dk κ) κ → (PK κ).Desc → PMF Bits}
  {keyW : MPKt (Dk κ) κ → (PK κ).Desc → PMF Bits}
  {keyR : Bridge.CInst (Dk κ) → Growing.Attribute κ × List Bool → (PK κ).Desc → PMF Bits}

/-- **The advantage against the circuit of a reduction with statistically simulated keys**: for an
implementation whose key law `keyS` is within `εg` of the ideal law `keyW` on the support of the
setup, and a circuit `B` realizing the simulated experiment whose key law `keyR` is within `εr` of
`keyW` on the selection coins in the support, both on the predicates that do not authorize the
attribute, the advantage of an adversary admissible in both worlds is at most the statistical loss,
`2 · A.cost · εg`, `2 · A.cost · εr` and the gap of `B` between a real and a uniform circular
Ring-LWE instance. -/
theorem advantage_le_circuit (hE : E.advOps = 0)
    (hL : KLaws (UK κ) (PK κ) impl (simG κ) (pwOf κ) (mpkWord (Dk κ)) (mskWord (Dk κ))
      (ctWord (Dk κ)) (setupWG κ) keyS (encWG κ) (simWG κ))
    {εg εr : ℝ≥0∞} (hεg : εg ≠ ⊤) (hεr : εr ≠ ⊤)
    (hKg : ∀ x, ∀ v ∈ (setupWG κ).support, ∀ C, (PK κ).eval C x = false →
      CloseTo (keyS v C) (keyW v.1 C) εg)
    (hKr : ∀ inst x, ∀ cs ∈ (BitString.uniformList (Red.selCoins Sw κ)).support, ∀ C,
      (PK κ).eval C x = false →
        CloseTo (keyR inst (x, cs) C) (keyW (Red.view Sw κ inst (x, cs)).1 C) εr)
    (hfin : lossK κ ≠ ⊤) {A : Program 3}
    (hA : DistAdmissible (ahGame (UK κ) (PK κ) impl (simG κ) (pwOf κ)) (pwOf κ) A E)
    {B : Program} (hB : Red.RealizesK Sw κ Growing.width_pos keyR A B) :
    |advantage (ahGame (UK κ) (PK κ) impl (simG κ) (pwOf κ)) (pwOf κ) A E| ≤
      (lossK κ).toReal + 2 * ((A.cost : ℝ≥0∞) * εg).toReal + 2 * ((A.cost : ℝ≥0∞) * εr).toReal +
        |B.acceptProb (CircularRingLWE.realLaw ((Regime.regime Sw).params κ)) -
          B.acceptProb (CircularRingLWE.idealLaw ((Regime.regime Sw).params κ))| := by
  have hB' : ∀ inst, B.run (Bridge.enc (Dk κ) inst) =
      Red.simInstK Sw κ Growing.width_pos keyR A inst := hB
  rw [Regime.realLaw_eq, Regime.idealLaw_eq, acceptProb_eq _ hB', acceptProb_eq _ hB']
  have hR : ∀ (x : Growing.Attribute κ) (inst : Bridge.CInst (Dk κ)),
      CloseTo (red (helperMap (Dk κ)) Sw (χfl Sw κ) (Predicate.attr x) inst)
        (redU κ (Predicate.attr x) inst) (εunif Sw κ (redCount κ)) :=
    fun x inst => redClose κ _ inst
  have h := advantage_le_secretKey (keyW := keyW) (εR := εunif Sw κ (redCount κ))
    (V' := fun x inst => redU κ (Predicate.attr x) inst) hL hE hA
    (close_setup κ) (fun _ => close_sim κ) (flood_at κ)
  replace h := h hR hKg hfin hεg
  have cR := abs_le.mp (acc_simInstK_close κ A hεr hKr
    (circReal (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ)) (helperMap (Dk κ)) (χs Sw κ) (χe Sw κ)))
  have cU := abs_le.mp (acc_simInstK_close κ A hεr hKr
    (circUnif (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ))))
  change _ ≤ _ + |prob (onRedU κ keyW A _) (guessOf (UK κ)) -
    prob (onRedU κ keyW A _) (guessOf (UK κ))| at h
  generalize prob (onRedU κ keyW A (circReal (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ))
    (helperMap (Dk κ)) (χs Sw κ) (χe Sw κ))) (guessOf (UK κ)) = dR at h cR
  generalize prob (onRedU κ keyW A (circUnif (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ))))
    (guessOf (UK κ)) = dU at h cU
  generalize prob ((circReal (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ)) (helperMap (Dk κ)) (χs Sw κ)
    (χe Sw κ)).bind fun inst => Red.simInstK Sw κ Growing.width_pos keyR A inst) accepts = gR
    at cR ⊢
  generalize prob ((circUnif (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ))).bind fun inst =>
    Red.simInstK Sw κ Growing.width_pos keyR A inst) accepts = gU at cU ⊢
  have hd : |dR - dU| ≤ |gR - gU| + 2 * ((A.cost : ℝ≥0∞) * εr).toReal := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      linarith [le_abs_self (gR - gU), neg_abs_le (gR - gU), cR.1, cR.2, cU.1, cU.2]
  linarith

/-- The loss at `κ` with statistically simulated keys: the statistical loss `lossK κ`, the keys of
the game and the keys of the reduction (`2^{-κ}` each, over the budget `2^κ`). -/
abbrev keyLossK (κ : ℕ) : ℝ≥0∞ := lossK κ + ((2 : ℝ≥0∞) ^ κ)⁻¹ + ((2 : ℝ≥0∞) ^ κ)⁻¹

/-- **The reduction at one index, with statistically simulated keys**: with the laws `KLaws` of the
game at `κ ≥ 1` for a key law `keyS` of the secret, a reduction circuit realizing `Red.simInstK` for a
key law `keyR` of its selection coins, and both laws within `2^{-64 κ}` per query of a common
ideal law `keyW` of the public key (on the support of the setup, respectively of the selection
coins, and the predicates that do not authorize the attribute), every adversary admissible in both
worlds and within the budget `2^κ` splits, at the loss `keyLossK κ`. -/
theorem split_key (hκ : 1 ≤ κ) (hE : E.advOps = 0)
    (hL : KLaws (UK κ) (PK κ) impl (simG κ) (pwOf κ) (mpkWord (Dk κ)) (mskWord (Dk κ))
      (ctWord (Dk κ)) (setupWG κ) keyS (encWG κ) (simWG κ))
    {εg εr : ℝ≥0∞} (hεg : εg ≤ ((2 : ℝ≥0∞) ^ (64 * κ))⁻¹) (hεr : εr ≤ ((2 : ℝ≥0∞) ^ (64 * κ))⁻¹)
    (hKg : ∀ x, ∀ v ∈ (setupWG κ).support, ∀ C, (PK κ).eval C x = false →
      CloseTo (keyS v C) (keyW v.1 C) εg)
    (hKr : ∀ inst x, ∀ cs ∈ (BitString.uniformList (Red.selCoins Sw κ)).support, ∀ C,
      (PK κ).eval C x = false →
        CloseTo (keyR inst (x, cs) C) (keyW (Red.view Sw κ inst (x, cs)).1 C) εr)
    (hfin : lossK κ ≠ ⊤) {c : Fin 3 × Bits → ℕ} {F : ℕ}
    (hB : ∀ A : Program 3, A.costWith c ≤ 2 ^ κ → ∃ B : Program,
      Red.RealizesK Sw κ Growing.width_pos keyR A B ∧ B.cost ≤ F * A.costWith c) :
    Split (ahGame (UK κ) (PK κ) impl (simG κ) (pwOf κ)) (pwOf κ) E c κ (keyLossK κ).toReal F
      (CircularRingLWE ((Regime.regime Sw).params κ)).problem := by
  intro A hA hc
  obtain ⟨B, hBr, hBc⟩ := hB A hc
  refine ⟨B, hBc, ?_⟩
  have htop : ((2 : ℝ≥0∞) ^ (64 * κ))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
  have hne : ((2 : ℝ≥0∞) ^ κ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
  have h := advantage_le_circuit κ hE hL (ne_top_of_le_ne_top htop hεg)
    (ne_top_of_le_ne_top htop hεr) hKg hKr hfin hA hBr
  have tg := keyLoss_cost_toReal_le A c hκ hc hεg
  have tr := keyLoss_cost_toReal_le A c hκ hc hεr
  have hs : (keyLossK κ).toReal =
      (lossK κ).toReal + (((2 : ℝ≥0∞) ^ κ)⁻¹).toReal + (((2 : ℝ≥0∞) ^ κ)⁻¹).toReal := by
    rw [keyLossK, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin, hne⟩) hne,
      ENNReal.toReal_add hfin hne]
  change _ ≤ 2 * _ + 2 * (B.acceptProb (CircularRingLWE.realLaw _) -
    B.acceptProb (CircularRingLWE.idealLaw _)) ^ 2
  refine sq_le_of_abs_le_add ?_
  rw [hs]
  linarith

end Index

/-! ### Efficiency -/

/-- **The efficiency hypothesis** for a reduction whose keys are drawn with the law `keyR` of its
selection coins: the conclusion of `Red.heffC_of`. -/
def EfficientK
    (keyR : ∀ κ : ℕ, Bridge.CInst (Dk κ) → Growing.Attribute κ × List Bool → (PK κ).Desc →
      PMF Bits) : Prop :=
  ∃ F : ℕ → ℕ, (∀ᶠ κ in atTop, F κ ≤ 2 ^ (28 * κ)) ∧
    ∀ (ch : ℕ → Fin 3 × List Bool → ℕ) (κ : ℕ), 1 ≤ κ → ∀ A : Program 3,
      A.costWith (ch κ) ≤ 2 ^ κ →
      ∃ B : Program, Red.RealizesK Sw κ Growing.width_pos (keyR κ) A B ∧
        B.cost ≤ F κ * A.costWith (ch κ)

/-- **The efficiency hypothesis from a family of circuits** realizing `Red.simInstK` with a polynomial
cost. -/
theorem efficientK_of_cost
    {keyR : ∀ κ : ℕ, Bridge.CInst (Dk κ) → Growing.Attribute κ × List Bool → (PK κ).Desc →
      PMF Bits}
    {red : ℕ → Program 3 → Program}
    (hR : ∀ κ, 1 ≤ κ → ∀ A : Program 3, Red.RealizesK Sw κ Growing.width_pos (keyR κ) A (red κ A))
    (hC : ∃ c d e : ℕ, e ≤ 20 ∧ ∀ (κ : ℕ) (A : Program 3),
      (red κ A).cost ≤ c * (κ + 1) ^ d * (A.cost + 1) ^ e) :
    EfficientK keyR :=
  Red.efficient_of_cost (Rz := fun κ A B => Red.RealizesK Sw κ Growing.width_pos (keyR κ) A B) hR hC

/-! ### Attribute hiding -/

/-- **Attribute hiding at `2^κ` with statistically simulated keys**, for `PredicateEncryption` at
the universes and classes of `GrowingBranchingPE`: for a family of implementations with the laws
`KLaws` eventually, whose key law `keyS κ` of the secret and the key law `keyR κ` of an efficient
reduction (`EfficientK`) are both eventually within `2^{-64 κ}` per query of a common ideal law
`keyW κ` of the public key, from circular Ring-LWE at the regime `Regime.regime Sw` hard at
`powTarget 28`, the assumption of `Hide.secure`. -/
theorem secure_key {impl : ℕ → AImpl}
    {keyS : ∀ κ : ℕ, MPKt (Dk κ) κ × MSKt (Dk κ) κ → (PK κ).Desc → PMF Bits}
    {keyW : ∀ κ : ℕ, MPKt (Dk κ) κ → (PK κ).Desc → PMF Bits}
    {keyR : ∀ κ : ℕ, Bridge.CInst (Dk κ) → Growing.Attribute κ × List Bool → (PK κ).Desc →
      PMF Bits}
    (hL : ∀ᶠ κ in atTop, KLaws (UK κ) (PK κ) (impl κ) (simG κ) (pwOf κ) (mpkWord (Dk κ))
      (mskWord (Dk κ)) (ctWord (Dk κ)) (setupWG κ) (keyS κ) (encWG κ) (simWG κ))
    (hKg : ∀ᶠ κ in atTop, ∀ x, ∀ v ∈ (setupWG κ).support, ∀ C, (PK κ).eval C x = false →
      CloseTo (keyS κ v C) (keyW κ v.1 C) ((2 : ℝ≥0∞) ^ (64 * κ))⁻¹)
    (hKr : ∀ᶠ κ in atTop, ∀ inst x,
      ∀ cs ∈ (BitString.uniformList (Red.selCoins Sw κ)).support, ∀ C,
        (PK κ).eval C x = false →
          CloseTo (keyR κ inst (x, cs) C) (keyW κ (Red.view Sw κ inst (x, cs)).1 C)
            ((2 : ℝ≥0∞) ^ (64 * κ))⁻¹)
    (heff : EfficientK keyR)
    (hp : Hard (fun κ => (CircularRingLWE ((Regime.regime Sw).params κ)).problem)
      (powTarget 28))
    (I : ℕ → OracleImpl (Oracle.join []).ops) :
    (PredicateEncryption (fun κ => (Growing.univ κ).Attr) (fun κ => (Growing.univ κ).Msg)
      (fun κ => Growing.BranchingPrograms Growing.width Growing.width_pos κ) growth(2 ^ κ)
      growth(2 ^ κ) []).prop PredicateEncryption.Req.attributeHiding (Oracle.join []) impl I := by
  obtain ⟨F, hF, hB⟩ := heff
  refine (attributeHiding_iff _ _ _ _ impl I).mpr ⟨fun κ => simG κ,
    decisionHard_of_split (stat := fun κ => (keyLossK κ).toReal) (F := F) ?_ ?_
      (pow_target hF) hp⟩
  · filter_upwards [eventually_loss_le, eventually_ge_atTop 1, hL, hKg, hKr] with κ hl hκ hL hKg
      hKr
    have hfin : lossK κ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (by simp)) hl
    exact split_key κ hκ rfl hL le_rfl le_rfl hKg hKr hfin
      (hB (fun κ => Ext.advCost (Oracle.join []) κ) κ hκ)
  · filter_upwards [eventually_loss_le, eventually_ge_atTop 6] with κ hl hκ
    exact loss_small_add3 hκ hl le_rfl le_rfl

open AdvancedCryptography.PE.BranchingProgram.Growing in
/-- **Attribute hiding of `GrowingBranchingPE` with statistically simulated keys**, in the form of
the proof field of `attributeHiding` in a submission whose premises of `attributeHiding` are
`[premise.CircularRingLWE (Regime.regime Sw) Subst.identity (powTarget 28)]`, the premises of
`Hide.attributeHiding`. -/
theorem attributeHiding_key {impl : ℕ → AImpl}
    {keyS : ∀ κ : ℕ, MPKt (Dk κ) κ × MSKt (Dk κ) κ → (PK κ).Desc → PMF Bits}
    {keyW : ∀ κ : ℕ, MPKt (Dk κ) κ → (PK κ).Desc → PMF Bits}
    {keyR : ∀ κ : ℕ, Bridge.CInst (Dk κ) → Growing.Attribute κ × List Bool → (PK κ).Desc →
      PMF Bits}
    (hL : ∀ᶠ κ in atTop, KLaws (UK κ) (PK κ) (impl κ) (simG κ) (pwOf κ) (mpkWord (Dk κ))
      (mskWord (Dk κ)) (ctWord (Dk κ)) (setupWG κ) (keyS κ) (encWG κ) (simWG κ))
    (hKg : ∀ᶠ κ in atTop, ∀ x, ∀ v ∈ (setupWG κ).support, ∀ C, (PK κ).eval C x = false →
      CloseTo (keyS κ v C) (keyW κ v.1 C) ((2 : ℝ≥0∞) ^ (64 * κ))⁻¹)
    (hKr : ∀ᶠ κ in atTop, ∀ inst x,
      ∀ cs ∈ (BitString.uniformList (Red.selCoins Sw κ)).support, ∀ C,
        (PK κ).eval C x = false →
          CloseTo (keyR κ inst (x, cs) C) (keyW κ (Red.view Sw κ inst (x, cs)).1 C)
            ((2 : ℝ≥0∞) ^ (64 * κ))⁻¹)
    (heff : EfficientK keyR)
    (hd : ∀ d ∈ [GrowingBranchingPE.premise.CircularRingLWE (Regime.regime Sw) Subst.identity
      (powTarget 28)], d.Holds)
    (I : ℕ → OracleImpl (Oracle.join []).ops) :
    GrowingBranchingPE.prop PredicateEncryption.Req.attributeHiding (Oracle.join []) impl I := by
  have hp := (premise_holds_iff (Regime.regime Sw) Subst.identity (powTarget 28)).mp
    (hd _ List.mem_cons_self)
  simp only [Subst.eval_identity] at hp
  show (PredicateEncryption (fun κ => (univ κ).Attr) (fun κ => (univ κ).Msg)
      (fun κ => BranchingPrograms width width_pos κ) growth(2 ^ κ) growth(2 ^ κ) []).prop
    PredicateEncryption.Req.attributeHiding (Oracle.join []) impl I
  exact secure_key hL hKg hKr heff hp I

end

end AdvancedCryptography.ExpLUT.MP12
