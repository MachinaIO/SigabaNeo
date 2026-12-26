import SigabaNeoStd.Lattices.PKE.Regev.Game
import SigabaNeoStd.Lattices.PKE.Regev.Hybrid
import SigabaNeoStd.Lattices.PKE.Regev.Schedule

/-!
# IND-CPA security of the Regev submission

The requirement `INDCPA` of the problem (`indcpa_iff`) for the Regev graph, from the laws of its
programs (`KeyGenSpec`, `EncSpec`), the reduction graphs (`Efficient`) and the premise
`Schedule.dlwePremise` (decision LWE on `Schedule.schedule` at `growth(2 ^ (32 κ))`).

For an adversary within the budget `2^κ`, the simulation is run once for each challenge bit. The
game is the simulation on a genuine pair (`guessProb_eq`); a reduction graph realizing it turns the
gap between a genuine and a uniform pair into an LWE gain (`gain_of_realizes`), which the premise at
slack `1` prices at `2^{31 κ}` per unit of squared gain (`decision_budget`). On a uniform pair the
simulation is statistically close to a law independent of the bit (`statistical`). The four gaps
are added before squaring (`four_gaps`). An adversary over the budget pays the full target, since
its squared advantage is at most `1`.

* `secure`: the requirement for every implementation of the random oracle satisfying its
  properties;
* `indcpa`: the same, in the form of the proof field of a submission whose premises of `INDCPA`
  are `[Schedule.dlwePremise]`.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Graph.Ops

open SigabaNeo.Primitives

open SigabaNeo.DSL SigabaNeo.Lattices Cslib Filter
open Regev.Math (Public unif samples dim width rows noise parameters loss loss_bound
  registry_real registry_ideal)

noncomputable section

variable {κ : ℕ} {A : Program 5} {b : Bool} {B : Program}

theorem acceptance (h : Realizes κ A b B) (D : PMF (Public (rows κ) (dim κ) (width κ))) :
    B.acceptProb (D.map Regev.Math.instanceWord) = prob (D.bind (simulate κ A b)) accepts := by
  have he : {w | accepts w = true} = {([true] : Bits)} := by ext; simp [accepts]
  unfold Program.acceptProb prob
  rw [he, PMF.toOuterMeasure_apply_singleton, PMF.bind_map]
  exact congrArg (fun d : PMF Bits => (d [true]).toReal) (congrArg (PMF.bind D) (funext h))

/-- A graph realizing the simulation gains the squared gap between a genuine and a uniform pair. -/
theorem gain_of_realizes (h : Realizes κ A b B) :
    (LWE (parameters κ)).problem.gain B =
      (prob ((samples (rows κ) (dim κ) (width κ) (noise κ)).bind (simulate κ A b)) accepts -
        prob ((unif (Public (rows κ) (dim κ) (width κ))).bind (simulate κ A b)) accepts) ^ 2 := by
  change (B.acceptProb (ModuleLWE.realLaw (parameters κ).toModule) -
    B.acceptProb (ModuleLWE.idealLaw (parameters κ).toModule)) ^ 2 = _
  rw [registry_real, registry_ideal, acceptance h, acceptance h]

/-- The premise at slack `1`: every graph pays `2^{31 κ}` per unit of gain. -/
theorem decision_budget (hp : Schedule.dlwePremise.Holds) :
    ∀ᶠ κ in atTop, ∀ B : Program,
      ((2 : ℝ) ^ κ) ^ 31 * (LWE (parameters κ)).problem.gain B ≤ B.cost := by
  filter_upwards [(Schedule.premise_iff.mp hp) 1 one_pos] with κ hk
  have he : (growth(2 ^ (32 * κ))).bound (-1) κ = ((2 : ℝ) ^ κ) ^ 31 := by
    norm_num [Growth.bound, Growth.scale, ← pow_mul]
    rw [← Real.rpow_natCast]
    push_cast
    rw [mul_comm]
  rw [← he]
  exact hk

private theorem computational (hκ : 2 ≤ κ) {F : ℕ}
    (hh : ∀ B : Program, ((2 : ℝ) ^ κ) ^ 31 * (LWE (parameters κ)).problem.gain B ≤ B.cost)
    (hF : F ≤ 2 ^ (28 * κ)) (h : Realizes κ A b B) (hc : B.cost ≤ F * advCost κ A) :
    16 * (2 : ℝ) ^ κ *
      (prob ((samples (rows κ) (dim κ) (width κ) (noise κ)).bind (simulate κ A b)) accepts -
        prob ((unif (Public (rows κ) (dim κ) (width κ))).bind (simulate κ A b)) accepts) ^ 2 ≤
      advCost κ A := by
  have h16 : (16 : ℝ) ≤ 2 ^ κ * 2 ^ κ := by
    calc (16 : ℝ) = 2 ^ 2 * 2 ^ 2 := by norm_num
      _ ≤ 2 ^ κ * 2 ^ κ := by gcongr <;> norm_num
  have hg := (LWE (parameters κ)).problem.gain_nonneg B
  rw [← gain_of_realizes h]
  have hF' : (F : ℝ) ≤ ((2 : ℝ) ^ κ) ^ 28 := by
    rw [← pow_mul, mul_comm]; exact_mod_cast hF
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2 : ℝ) ^ κ) ^ 28)
  calc
    _ ≤ ((2 : ℝ) ^ κ) ^ 28 * (2 ^ κ * 2 ^ κ * 2 ^ κ * (LWE (parameters κ)).problem.gain B) := by
      gcongr
    _ = ((2 : ℝ) ^ κ) ^ 31 * (LWE (parameters κ)).problem.gain B := by ring
    _ ≤ B.cost := hh B
    _ ≤ (F : ℝ) * advCost κ A := by exact_mod_cast hc
    _ ≤ _ := by gcongr

private theorem four_gaps (T C x y j u v : ℝ) (ht : 0 ≤ T)
    (h₁ : 16 * T * (x - u) ^ 2 ≤ C) (h₂ : 16 * T * (y - v) ^ 2 ≤ C)
    (h₃ : 16 * T * (u - j) ^ 2 ≤ C) (h₄ : 16 * T * (v - j) ^ 2 ≤ C) : T * (x - y) ^ 2 ≤ C := by
  have hs : (x - y) ^ 2 ≤ 4 * ((x - u) ^ 2 + (y - v) ^ 2 + (u - j) ^ 2 + (v - j) ^ 2) := by
    nlinarith [sq_nonneg ((x - j) + (y - j)), sq_nonneg ((x - u) - (u - j)),
      sq_nonneg ((y - v) - (v - j))]
  linarith [mul_le_mul_of_nonneg_left hs ht]

theorem one_le_advCost (κ : ℕ) (A : Program 5) : 1 ≤ advCost κ A :=
  A.one_le_cost.trans (A.cost_le_costWith _)

private theorem small {impl : RImpl} (himpl : IsRegev impl) (hk : KeyGenSpec) (he : EncSpec)
    {I : ℕ → OracleImpl Regev.Math.oracle.ops} (hI : Regev.Math.oracle.Holds I) (hκ : 2 ≤ κ)
    {F : ℕ}
    (hh : ∀ B : Program, ((2 : ℝ) ^ κ) ^ 31 * (LWE (parameters κ)).problem.gain B ≤ B.cost)
    (hF : F ≤ 2 ^ (28 * κ))
    (hr : ∀ b : Bool, ∃ B : Program, Realizes κ A b B ∧ B.cost ≤ F * advCost κ A) :
    (2 : ℝ) ^ κ * (advantage (lrGame impl κ) (input κ) A (roExt I κ)) ^ 2 ≤ advCost κ A := by
  obtain ⟨Bt, ht, hct⟩ := hr true
  obtain ⟨Bf, hf, hcf⟩ := hr false
  have stat (b : Bool) : 16 * (2 : ℝ) ^ κ *
      (prob ((unif (Public (rows κ) (dim κ) (width κ))).bind (simulate κ A b)) accepts -
        prob (idealOutput κ A) accepts) ^ 2 ≤ advCost κ A := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (statistical κ A b) 2
    rw [sq_abs] at hs
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans
      ((loss_bound κ).trans (by exact_mod_cast one_le_advCost κ A))
  rw [advantage, guessProb_eq himpl hk he hI, guessProb_eq himpl hk he hI]
  exact four_gaps _ _ _ _ _ _ _ (by positivity) (computational hκ hh hF ht hct)
    (computational hκ hh hF hf hcf) (stat true) (stat false)

private theorem prob_range {α : Type} (D : PMF α) (f : α → Bool) :
    prob D f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, by
    unfold prob
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (Cslib.Probability.PMF.toOuterMeasure_le_one D {x | f x})⟩

private theorem large (h : budget κ ≤ advCost κ A) (impl : RImpl) (E : Ext) :
    (2 : ℝ) ^ κ * (advantage (lrGame impl κ) (input κ) A E) ^ 2 ≤ advCost κ A := by
  have hr (b : Bool) : Prog.guessProb (lrGame impl κ) (input κ) A b E ∈ Set.Icc (0 : ℝ) 1 :=
    prob_range _ _
  have hs : (advantage (lrGame impl κ) (input κ) A E) ^ 2 ≤ 1 := by
    rw [advantage]
    obtain ⟨ht, ht'⟩ := hr true
    obtain ⟨hf, hf'⟩ := hr false
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith
  exact (mul_le_of_le_one_right (by positivity) hs).trans
    (by unfold budget at h; exact_mod_cast h)

/-- **IND-CPA security of the Regev graph**: the requirement `INDCPA` of the problem, for every
implementation of the random oracle satisfying its properties. -/
theorem secure (hk : KeyGenSpec) (he : EncSpec) (hE : Efficient) (hp : Schedule.dlwePremise.Holds)
    {impl : RImpl} (himpl : IsRegev impl) (I : ℕ → OracleImpl Regev.Math.oracle.ops)
    (hI : Regev.Math.oracle.Holds I) :
    Regev.Math.problem.prop PublicKeyEncryption.Req.INDCPA Regev.Math.oracle impl I := by
  rw [indcpa_iff]
  obtain ⟨F, hF, hsim⟩ := hE
  intro ε hε
  filter_upwards [hF, hsim, decision_budget hp, eventually_ge_atTop 2] with κ hF hsim hh hκ A
  have hpow : (growth(2 ^ κ)).bound (-ε) κ ≤ (2 : ℝ) ^ κ := by
    norm_num [Growth.bound, Growth.scale]
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simpa using mul_le_mul_of_nonneg_right (show 1 + -ε ≤ 1 by linarith)
      (Nat.cast_nonneg (α := ℝ) κ)
  unfold advGain
  split
  · apply le_trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))
    change _ ≤ ((advCost κ A : ℕ) : ℝ)
    rcases le_total (advCost κ A) (budget κ) with hc | hc
    · exact small himpl hk he hI hκ hh hF (hsim A hc)
    · exact large hc impl _
  · simp

/-- `secure` in the form of the proof field of `INDCPA` in a submission of the Regev graph whose
premises of `INDCPA` are `[Schedule.dlwePremise]`. -/
theorem indcpa (hk : KeyGenSpec) (he : EncSpec) (hE : Efficient) (impl : RImpl)
    (himpl : IsRegev impl) (hd : ∀ d ∈ [Schedule.dlwePremise], d.Holds)
    (I : ℕ → OracleImpl Regev.Math.oracle.ops) (hI : Regev.Math.oracle.Holds I) :
    Regev.Math.problem.prop PublicKeyEncryption.Req.INDCPA Regev.Math.oracle impl I :=
  secure hk he hE (hd _ List.mem_cons_self) himpl I hI

end

end SigabaNeo.Lattices.PKE.Regev
