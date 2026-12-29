import PE.ExpLUT.WideNoise
import PE.ExpLUT.Bounds.Loss

/-!
# Concrete statistical error of the adaptive experiment

The shorter arrays satisfy the original count bounds. The statistical
inequalities below hold for the full wide gadget. Passing to the packed view
only changes the deterministic word encoders, as in PackedGame.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Wide

open SigabaNeo.Lattices Cslib Cslib.Probability Dim Samplers Bounds
open scoped ENNReal

theorem delta1_le_any (D : Dims) (T : Setting (Rg D)) (Pos : Type) [Fintype Pos] {p e : ℕ}
    (hP : Fintype.card (PrI T Pos) ≤ 2 ^ p) (h : 2 * (D.K * D.N) + 2 * (p + e) ≤ D.mb) :
    delta1 T (Wb D) Pos ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  unfold delta1
  exact lhl_le _ _ hP (card_fun_Rg_le D 2) (by rw [Fintype.card_fin]; exact h)

theorem delta5_le_any (D : Dims) (T : Setting (Rg D)) (Pos : Type) [Fintype Pos] {p e : ℕ}
    (hP : Fintype.card (PrI T Pos) ≤ 2 ^ p) (h : 3 * (D.K * D.N) + 2 * (p + e) ≤ D.mb) :
    delta5 T (Wb D) Pos ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  unfold delta5
  exact lhl_le _ _ hP (card_fun_Rg_le D 3) (by rw [Fintype.card_fin]; exact h)

theorem deltaT_le_any (D : Dims) (T : Setting (Rg D)) {p e : ℕ} (hP : T.τ ≤ 2 ^ p)
    (h : 2 * (D.K * D.N) + 2 * (p + e) ≤ D.mb) :
    deltaT T (Wb D) ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  unfold deltaT
  exact lhl_le _ _ (by rw [Fintype.card_fin]; exact hP) (card_fun_Rg_le D 2)
    (by rw [Fintype.card_fin]; exact h)


variable (S κ : ℕ)

theorem flood_size : floodCount (scheme S κ) (Pos κ) ≤ 2 ^ (12 * E S κ + 5) := by
  have hb : (scheme S κ).b ≤ (scheme S κ).τ := by
    change addr S ≤ 8 * unit S κ
    have := addr_le_unit S κ
    omega
  rw [floodCount_eq]
  exact pmono (floodCount_shape _ _ _ _ hb (τ_pow S κ)
    (by rw [Fintype.card_fin]; exact kappa_le S κ)) (by omega)

theorem card_PrI_le :
    Fintype.card (PrI (scheme S κ) (Pos κ)) ≤ 2 ^ (12 * E S κ + 5) := by
  refine le_trans (le_of_eq ?_) (flood_size S κ)
  rw [floodCount_eq]
  simp only [PrI, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Col, Dig]
  ring

theorem delta1_mul_le :
    delta1 (scheme S κ) (Wb (dims S κ)) (Pos κ) * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ :=
  mul256_le κ (delta1_le_any (dims S κ) (scheme S κ) (Pos κ) (card_PrI_le S κ)
    (by rw [mb_eq]; have := lhl_room S κ; omega))

/-- **`δ₅ · 256^κ ≤ 2^{−2κ}`.** -/
theorem delta5_mul_le :
    delta5 (scheme S κ) (Wb (dims S κ)) (Pos κ) * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ :=
  mul256_le κ (delta5_le_any (dims S κ) (scheme S κ) (Pos κ) (card_PrI_le S κ)
    (by rw [mb_eq]; have := lhl_room S κ; omega))

/-- **`δ_T · 256^κ ≤ 2^{−2κ}`.** -/
theorem deltaT_mul_le :
    deltaT (scheme S κ) (Wb (dims S κ)) * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ :=
  mul256_le κ (deltaT_le_any (dims S κ) (scheme S κ) (pmono (τ_pow S κ) (by omega : E S κ ≤ 12 * E S κ + 5))
    (by rw [mb_eq]; have := lhl_room S κ; omega))

theorem flood_mul_le (hκ : 1 ≤ κ) :
    (floodCount (scheme S κ) (Pos κ) : ℝ≥0∞) *
        ((((dims S κ).N * (Fintype.card (Wb (dims S κ)) * 16) : ℕ) : ℝ≥0∞) /
          ((2 ^ floodBits S κ : ℕ) : ℝ≥0∞)) * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ := by
  refine mul256_le κ (count_div_le _ _ (p := 12 * E S κ + 5) (x := E S κ + (5 * E S κ + 4))
    (flood_size S κ) ?_ (flood_room S κ hκ))
  rw [Fintype.card_fin]
  exact pmul (N_le S κ) (pmul (mb_le S κ) (by norm_num : 16 ≤ 2 ^ 4))

theorem statLoss_le (hκ : 1 ≤ κ) {εS εU εfl : ℝ≥0∞}
    (hS : εS * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹) (hU : εU * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹)
    (hfl : εfl * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹) :
    statLoss (S := scheme S κ) (Wb := Wb (dims S κ)) (Pos := Pos κ) εS εU εfl ≤
      ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
  unfold statLoss
  have h1 := term_le hκ (delta1_mul_le S κ)
  have hT := term_le hκ (deltaT_mul_le S κ)
  have h5 := term_le hκ (delta5_mul_le S κ)
  exact eight_terms _ (term_le hκ hS) h1 (term_le hκ hfl) hT h5 hT (term_le hκ hS) (term_le hκ hU)

/-- The flooding distance of `hflood_floodRing` at `dims S κ` (`Bχ = 16`, `W = 2^{floodBits}`). -/
noncomputable def lossFlood : ℝ≥0∞ :=
  (floodCount (scheme S κ) (Pos κ) : ℝ≥0∞) *
    ((((dims S κ).N * (Fintype.card (Wb (dims S κ)) * 16) : ℕ) : ℝ≥0∞) /
      ((2 ^ floodBits S κ : ℕ) : ℝ≥0∞))

/-- `statLoss_le` with the flooding distance `lossFlood`. -/
theorem statLoss_le_flood (hκ : 1 ≤ κ) {εS εU : ℝ≥0∞}
    (hS : εS * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹) (hU : εU * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹) :
    statLoss (S := scheme S κ) (Wb := Wb (dims S κ)) (Pos := Pos κ) εS εU (lossFlood S κ) ≤
      ((2 : ℝ≥0∞) ^ κ)⁻¹ :=
  statLoss_le S κ hκ hS hU (flood_mul_le S κ hκ)

theorem flood_at :
    ∀ eb ∈ (iidLaw (χe S κ) (BCol (Wb (dims S κ)) (scheme S κ).τ)).support,
      ∀ zr : PrI (scheme S κ) (Pos κ) → Wb (dims S κ) → Bool,
        CloseTo ((floodLaw (scheme S κ) (Pos κ) (χfl S κ)).map (· + floodShift eb zr))
          (floodLaw (scheme S κ) (Pos κ) (χfl S κ)) (lossFlood S κ) := by
  intro eb heb zr
  have h := hflood_floodRing (S := scheme S κ) (Pos := Pos κ) (Wb := Wb (dims S κ))
    (norm S κ) (norm_eq S κ) (2 ^ floodBits S κ) (χ := χe S κ) (Bχ := 16)
    (cbd_short S κ) eb heb zr
  unfold lossFlood χfl
  convert h using 1

end AdvancedCryptography.ExpLUT.Wide
