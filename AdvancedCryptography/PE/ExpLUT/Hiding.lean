import PE.ExpLUT.HidingLaws
import PE.ExpLUT.HidingCoins
import PE.ExpLUT.ReductionGoals
import PE.ExpLUT.Regime
import PE.GrowingBranchingPE

/-!
# Bounds for the attribute-hiding reduction

The reduction uses the same circular Ring-LWE premise and adversary budget as
the submission. The view sampled from finite coins is compared with the
reduction game here. The two adaptive changes of the simulated and real
key laws are accounted for in `MP12.KeySplit`.
-/

set_option linter.unusedSectionVars false

namespace AdvancedCryptography.ExpLUT

open SigabaNeo.Primitives

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices Cslib Cslib.Probability AdvancedCryptography.PE
  Filter
open scoped ENNReal

noncomputable section

/-! ### From a reduction at each index to `DecisionHard` -/

/-- At the index `κ`: every adversary admissible in both worlds (the only ones `advGain` counts)
and within the budget `2^κ` has a circuit `B` costing at most `F` times as much whose gain on `Q`
bounds its squared advantage, up to twice the squared loss `stat`. -/
def Split (g : Bool → SigabaNeo.DSL.Prog Unit) (input : Bits) (E : Ext) (c : Fin 3 × Bits → ℕ)
    (κ : ℕ) (stat : ℝ) (F : ℕ) (Q : Problem) : Prop :=
  ∀ A : Program 3, DistAdmissible g input A E → A.costWith c ≤ 2 ^ κ → ∃ B : Program,
    B.cost ≤ F * A.costWith c ∧ advantage g input A E ^ 2 ≤ 2 * stat ^ 2 + 2 * Q.gain B

theorem bound_le_pow {ε : ℝ} (hε : 0 < ε) (κ : ℕ) :
    (growth(2 ^ κ)).bound (-ε) κ ≤ (2 : ℝ) ^ κ := by
  norm_num [Size.bound, Size.scale]
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simpa using mul_le_mul_of_nonneg_right (show 1 + -ε ≤ 1 by linarith)
    (Nat.cast_nonneg (α := ℝ) κ)

private theorem prob_range {α : Type} (D : PMF α) (f : α → Bool) :
    prob D f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, by
    unfold prob
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one D {x | f x})⟩

theorem advantage_sq_le_one {ops : ℕ} (g : Bool → SigabaNeo.DSL.Prog Unit) (input : Bits)
    (A : Program ops) (E : Ext) : advantage g input A E ^ 2 ≤ 1 := by
  have hr (b : Bool) : SigabaNeo.DSL.Prog.guessProb g input A b E ∈ Set.Icc (0 : ℝ) 1 :=
    prob_range _ _
  rw [advantage]
  obtain ⟨ht, ht'⟩ := hr true
  obtain ⟨hf, hf'⟩ := hr false
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith

/-- **`DecisionHard` at `2^κ` from a reduction at each index**: the loss is eventually small
(`4 · 2^κ · stat² ≤ 1`), and the strength `T` of `Q` covers the budget times the cost factor with
some slack. -/
theorem decisionHard_of_split {g : ℕ → Bool → SigabaNeo.DSL.Prog Unit} {input : ℕ → Bits}
    {E : ℕ → Ext} {c : ℕ → Fin 3 × Bits → ℕ} {stat : ℕ → ℝ} {F : ℕ → ℕ} {Q : ℕ → Problem} {T : Size .bound}
    (hsplit : ∀ᶠ κ in atTop, Split (g κ) (input κ) (E κ) (c κ) κ (stat κ) (F κ) (Q κ))
    (hstat : ∀ᶠ κ in atTop, 4 * (2 : ℝ) ^ κ * stat κ ^ 2 ≤ 1)
    (hT : ∃ η : ℝ, 0 < η ∧ ∀ᶠ κ in atTop, 4 * (2 : ℝ) ^ κ * F κ ≤ T.bound (-η) κ)
    (hQ : Hard Q T) : DecisionHard 3 c g input E growth(2 ^ κ) := by
  obtain ⟨η, hη, hT⟩ := hT
  intro ε hε
  filter_upwards [hsplit, hstat, hT, hQ η hη] with κ hs hst hTk hQk A
  unfold advGain
  split
  case isFalse => simp
  rename_i hadm
  have hc1 : (1 : ℝ) ≤ A.costWith (c κ) := by
    exact_mod_cast A.one_le_cost.trans (A.cost_le_costWith _)
  have key : (2 : ℝ) ^ κ * advantage (g κ) (input κ) A (E κ) ^ 2 ≤ A.costWith (c κ) := by
    rcases le_total (A.costWith (c κ)) (2 ^ κ) with h | h
    · obtain ⟨B, hB, hadv⟩ := hs A hadm h
      have hg := (Q κ).gain_nonneg B
      have hB1 : (1 : ℝ) ≤ B.cost := by exact_mod_cast B.one_le_cost
      have hBc : (B.cost : ℝ) ≤ F κ * A.costWith (c κ) := by exact_mod_cast hB
      have hF : (0 : ℝ) < F κ := by
        rcases Nat.eq_zero_or_pos (F κ) with h0 | h0
        · rw [h0] at hBc; simp at hBc; rw [hBc] at hB1; norm_num at hB1
        · exact_mod_cast h0
      have hgain : 4 * (2 : ℝ) ^ κ * (Q κ).gain B ≤ A.costWith (c κ) := by
        refine le_of_mul_le_mul_left ?_ hF
        calc (F κ : ℝ) * (4 * 2 ^ κ * (Q κ).gain B) = (4 * 2 ^ κ * F κ) * (Q κ).gain B := by ring
          _ ≤ T.bound (-η) κ * (Q κ).gain B := mul_le_mul_of_nonneg_right hTk hg
          _ ≤ B.cost := hQk B
          _ ≤ F κ * A.costWith (c κ) := hBc
      have hm := mul_le_mul_of_nonneg_left hadv (by positivity : (0 : ℝ) ≤ 2 ^ κ)
      nlinarith
    · exact (mul_le_of_le_one_right (by positivity) (advantage_sq_le_one ..)).trans
        (by exact_mod_cast h)
  exact (mul_le_mul_of_nonneg_right (bound_le_pow hε κ) (sq_nonneg _)).trans key

/-! ### Tools at one index -/

section Index

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {S : Setting R} {Wb J Pos : Type}
  [Fintype Wb] [DecidableEq Wb] [Nonempty Wb] [Fintype J] [DecidableEq J] [Fintype Pos]
  [DecidableEq Pos]

theorem acceptProb_eq (encInst : CircInst S Wb J → Bits) {B : Program}
    {f : CircInst S Wb J → PMF Bits} (hB : ∀ inst, B.run (encInst inst) = f inst)
    (D : PMF (CircInst S Wb J)) : B.acceptProb (D.map encInst) = prob (D.bind f) accepts := by
  have he : {w | accepts w = true} = {([true] : Bits)} := by ext; simp [accepts]
  unfold Program.acceptProb prob
  rw [he, PMF.toOuterMeasure_apply_singleton, PMF.bind_map]
  exact congrArg (fun d : PMF Bits => (d [true]).toReal) (congrArg (PMF.bind D) (funext hB))

end Index

theorem loss_small {s : ℝ≥0∞} {κ : ℕ} (hκ : 2 ≤ κ) (h : s ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹) :
    4 * (2 : ℝ) ^ κ * s.toReal ^ 2 ≤ 1 := by
  have hne : ((2 : ℝ≥0∞) ^ κ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
  have hr : s.toReal ≤ ((2 : ℝ) ^ κ)⁻¹ := by
    have := ENNReal.toReal_mono hne h
    simpa [ENNReal.toReal_inv] using this
  have h0 : 0 ≤ s.toReal := ENNReal.toReal_nonneg
  have hp : (0 : ℝ) < 2 ^ κ := by positivity
  have h4 : (4 : ℝ) ≤ 2 ^ κ := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ κ := pow_le_pow_right₀ (by norm_num) hκ
  have hsq : s.toReal ^ 2 ≤ ((2 : ℝ) ^ κ)⁻¹ ^ 2 := pow_le_pow_left₀ h0 hr 2
  calc 4 * (2 : ℝ) ^ κ * s.toReal ^ 2 ≤ 4 * 2 ^ κ * ((2 : ℝ) ^ κ)⁻¹ ^ 2 := by gcongr
    _ = 4 * ((2 : ℝ) ^ κ)⁻¹ := by field_simp
    _ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hp]; exact h4

open SigabaNeo.Lattices.Regimes (CircularRingLWERegime)
open AdvancedCryptography.PE.BranchingProgram.Growing in
/-- The premise on circular Ring-LWE at the regime `θ`, the substitution `σ` and the strength
`T`. -/
theorem premise_holds_iff (θ : CircularRingLWERegime) (σ : Subst) (T : Size .bound) :
    (GrowingBranchingPE.premise.CircularRingLWE θ σ T).Holds ↔
      Hard (fun κ => (CircularRingLWE (θ.params (σ.eval κ))).problem) T := by
  unfold Premise.Holds GrowingBranchingPE.premise.CircularRingLWE
  dsimp only
  exact Iff.rfl

/-- The strength `2^{(c+4) κ}`. -/
def powTarget (c : ℕ) : Size .bound :=
  .exponential ((c : ℚ) + 4) 1 0 (by positivity) (Or.inl one_pos)

/-- `2^{(c+4) κ}` covers `4 · 2^κ · F κ` at slack `1` when `F κ ≤ 2^{c κ}`. -/
theorem pow_target {c : ℕ} {F : ℕ → ℕ} (hF : ∀ᶠ κ in atTop, F κ ≤ 2 ^ (c * κ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ κ in atTop, 4 * (2 : ℝ) ^ κ * F κ ≤ (powTarget c).bound (-η) κ := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hF, eventually_ge_atTop 1] with κ hF hκ
  have he : (powTarget c).bound (-1) κ = (2 : ℝ) ^ ((c + 3) * κ) := by
    simp only [Size.bound, Size.scale, powTarget, Size.c, Size.d, Size.e]
    norm_num
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [he]
  have hF' : (F κ : ℝ) ≤ 2 ^ (c * κ) := by exact_mod_cast hF
  calc 4 * (2 : ℝ) ^ κ * F κ ≤ 2 ^ (2 * κ) * 2 ^ κ * 2 ^ (c * κ) := by
        gcongr
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * κ) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 2 ^ ((c + 3) * κ) := by rw [← pow_add, ← pow_add]; ring_nf

/-! ### Authorized key queries: `oracleR` is the masked experiment -/

section OracleR

variable {U : Universe} {Sig : Type}

/-- **`oracleR` is the oracle of the masked challenger**: answering an authorized key query with
the empty word (and raising `bad`) is the oracle of `sp.mask ax`, when `ax` reads the selected
attribute from every secret in the support of the setup. -/
theorem runWith_oracleR {α : Type} (sp : Generic.Spec U Sig) (ax : Sig → U.Attr)
    (hax : ∀ x, ∀ σ ∈ (sp.setup x).support, ax σ = x)
    (program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α) :
    ProbOracleComp.runWith (Red.oracleR sp) program ({} : Generic.GState U Sig) =
      ProbOracleComp.runWith (Generic.oracle (sp.mask ax)) program {} := by
  have h := ProbOracleComp.runWith_map_state_of_invariant (Red.oracleR sp)
    (Generic.oracle (sp.mask ax)) id (Generic.InSupport sp) ?_ ?_ program {}
    (fun σ h => by simp at h)
  · have hid' : (fun x : α × Generic.GState U Sig => match x with | (a, s') => (a, id s')) = id :=
      funext fun _ => rfl
    rw [hid', PMF.map_id] at h
    exact h
  · intro q s hs a s' h
    rcases s with ⟨attr, sec, msg, bad⟩
    unfold Red.oracleR at h
    split_ifs at h with hq hk
    · split at h
      · rw [PMF.mem_support_map_iff] at h
        obtain ⟨σ, hσ, he⟩ := h
        cases he
        intro σ' hσ'
        simp only [Option.some.injEq] at hσ'
        subst hσ'
        rename_i x _ _
        exact ⟨x, rfl, hσ⟩
      · rw [PMF.mem_support_pure_iff] at h; cases h; exact hs
    · split at h
      · split_ifs at h
        · rw [PMF.mem_support_pure_iff] at h; cases h; exact hs
        · rw [PMF.mem_support_map_iff] at h
          obtain ⟨sk, -, he⟩ := h; cases he; exact hs
      · rw [PMF.mem_support_pure_iff] at h; cases h; exact hs
    · split at h
      · rw [PMF.mem_support_map_iff] at h
        obtain ⟨ct, -, he⟩ := h; cases he; exact hs
      · rw [PMF.mem_support_pure_iff] at h; cases h; exact hs
  · intro q s hs
    have hid : (fun r : List Bool × Generic.GState U Sig => (r.1, id r.2)) = id :=
      funext fun _ => rfl
    rw [hid, PMF.map_id]
    rcases s with ⟨attr, sec, msg, bad⟩
    by_cases hq : q.1 = selectOp
    · rcases attr with _ | x
      · rcases hd : decode U.encAttr q.2 with _ | x
        · simp [Red.oracleR, Generic.oracle, Generic.oracleWith, hq, hd]
        · simp [Red.oracleR, Generic.oracle, Generic.oracleWith, hq, hd, Generic.Spec.mask]
      · simp [Red.oracleR, Generic.oracle, Generic.oracleWith, hq]
    · rcases attr with _ | x
      · simp [Red.oracleR, Generic.oracle, Generic.oracleWith, hq]
      · rcases sec with _ | σ
        · simp [Red.oracleR, Generic.oracle, Generic.oracleWith, hq]
        · obtain ⟨y, hy, hσ⟩ := hs σ rfl
          simp only [Option.some.injEq] at hy
          subst hy
          unfold Red.oracleR Generic.oracle Generic.oracleWith
          simp only [hq, ↓reduceIte]
          by_cases hk : q.1 = keyGenOp
          · simp only [hk, ↓reduceIte]
            by_cases ha : sp.auth q.2 x
            · simp [Generic.Spec.mask, hax _ σ hσ, ha]
            · simp [Generic.Spec.mask, hax _ σ hσ, ha]
          · simp only [hk, ↓reduceIte]
            rcases msg with _ | μ₀ <;> rcases hdm : decode U.encMsg q.2 with _ | μ <;>
              simp [Generic.Spec.mask]

end OracleR

/-! ### The concrete experiment on an instance -/

namespace Hide

open Dim Samplers Arch Bounds AdvancedCryptography.PE.BranchingProgram

/-- **The reduction's view drawn from its coins**: the selection coins read by `Red.selView`
(`B⁽²⁾`, `H⁽²⁾`, `d₂` with `unifRing`, the flooding errors and the programming bits). -/
noncomputable def redU (κ : ℕ) (xa : Pos κ → ℕ) (inst : Bridge.CInst (Dk κ)) :
    PMF (MPKt (Dk κ) κ × CTt (Dk κ) κ) :=
  (BitString.uniformList (Red.selCoins Sw κ)).map
    (Red.redView (Dk κ) κ Sw (floodBits Sw κ) inst xa)

/-- **The reduction's own coins**: at every index, the view `red` (with exactly uniform `B⁽²⁾`,
`H⁽²⁾`, `d₂`) is within `εunif (redCount κ)` (`(m_B + τ + 2 τ |J| + 1) N / 2^K`) of the view
`redU` the reduction draws from its coins. -/
def RedClose : Prop :=
  ∀ (κ : ℕ) (xa : Pos κ → ℕ) (inst : Bridge.CInst (Dk κ)),
    CloseTo (red (helperMap (Dk κ)) Sw (χfl Sw κ) xa inst) (redU κ xa inst)
      (εunif Sw κ (redCount κ))

/-- **The reduction's own coins are close to uniform** (`closeTo_red_redView`). -/
theorem redClose : RedClose := by
  intro κ xa inst
  have h := closeTo_red_redView (Dk κ) κ (floodBits Sw κ) Sw xa inst
  have hχ : χfl Sw κ = χc (Dk κ) (floodBits Sw κ) := (χfl_coins Sw κ).symm
  rw [hχ]
  refine h.mono (le_of_eq ?_)
  simp only [εunif, redCount, cB, cJ, cC, Fintype.card_prod]
  push_cast
  ring

instance (κ : ℕ) : Nonempty (Wb (Dk κ)) :=
  ⟨⟨0, by
    show 0 < mbar Sw κ
    have := sixteen_le_unit Sw κ
    unfold mbar
    omega⟩⟩

/-- The statistical loss at `κ`: the setup and the reduction's coins, the simulator and the
flooding (`eventually_loss_le`). -/
noncomputable abbrev lossK (κ : ℕ) : ℝ≥0∞ :=
  statLoss (S := setting (Dk κ)) (Wb := Wb (Dk κ)) (Pos := Pos κ)
    (εunif Sw κ (setupCount κ) + εunif Sw κ (redCount κ)) (εunif Sw κ (simCount κ)) (εflD Sw κ)

end Hide

end

end AdvancedCryptography.ExpLUT
