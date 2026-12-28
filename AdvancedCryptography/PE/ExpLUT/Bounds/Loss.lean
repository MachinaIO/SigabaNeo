import PE.ExpLUT.Bounds.Stat
import PE.ExpLUT.GameHybrid

/-!
# The statistical loss at `dims S κ`

`statLoss εS εU εfl` of `PE.ExpLUT.GameHybrid` (the loss `Data.loss` of `PE.ExpLUT.Hiding`) at
`setting (dims S κ)`, `Wb (dims S κ)`, `Pos κ` is at most `2^{−κ}` for `κ ≥ 1` whenever each of
`εS`, `εU`, `εfl`, multiplied by `256^κ`, is at most `2^{−2κ}` (`statLoss_le`): the five hybrid
distances `δ₁`, `δ_T` (twice), `δ₅` satisfy this by `Bounds.Stat`, so each of the eight terms is
at most `(8 · 2^κ)⁻¹`.

* `statLoss_le_flood`: the same with `εfl` the flooding distance of `hflood_floodRing`
  (`flood_mul_le`);
* `statLoss_le_unif`: the same with `εS = cS · (N · 2^{−K})`, `εU = cU · (N · 2^{−K})` (the distances
  of `cS`, `cU` uniform-ish ring elements, `Samplers.closeTo_unifFamLaw`) for `cS, cU ≤ 2^p`,
  `p ≤ 1000 unit²`;
* `eventually_statLoss_le`: the form of `hloss` of `PE.ExpLUT.Hiding.secure`.
-/

namespace AdvancedCryptography.ExpLUT.Bounds

open SigabaNeo.Lattices Dim Filter
open scoped ENNReal

/-- A term `d` with `d · 256^κ ≤ 2^{−2κ}` is at most `(8 · 2^κ)⁻¹` for `κ ≥ 1`. -/
theorem term_le {d : ℝ≥0∞} {κ : ℕ} (hκ : 1 ≤ κ) (h : d * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹) :
    d ≤ (8 * (2 : ℝ≥0∞) ^ κ)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le]
  have h8 : (8 : ℝ≥0∞) * 2 ^ κ ≤ 256 ^ κ := by
    have : (8 : ℝ≥0∞) * 2 ^ κ = 2 ^ (κ + 3) := by rw [pow_add]; norm_num; ring
    rw [this, show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc d * (8 * 2 ^ κ) ≤ d * 256 ^ κ := by gcongr
    _ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ := h
    _ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))

theorem eight_terms (x : ℝ≥0∞) {a b c d e f g h : ℝ≥0∞} (ha : a ≤ (8 * x)⁻¹)
    (hb : b ≤ (8 * x)⁻¹) (hc : c ≤ (8 * x)⁻¹) (hd : d ≤ (8 * x)⁻¹) (he : e ≤ (8 * x)⁻¹)
    (hf : f ≤ (8 * x)⁻¹) (hg : g ≤ (8 * x)⁻¹) (hh : h ≤ (8 * x)⁻¹) :
    (a + (b + c + d)) + ((e + f) + (g + h)) ≤ x⁻¹ := by
  have hx : 8 * (8 * x)⁻¹ = x⁻¹ := by
    rw [ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  calc (a + (b + c + d)) + ((e + f) + (g + h)) ≤
        ((8 * x)⁻¹ + ((8 * x)⁻¹ + (8 * x)⁻¹ + (8 * x)⁻¹)) +
          (((8 * x)⁻¹ + (8 * x)⁻¹) + ((8 * x)⁻¹ + (8 * x)⁻¹)) := by gcongr
    _ = 8 * (8 * x)⁻¹ := by ring
    _ = x⁻¹ := hx

variable (S κ : ℕ)

/-- **The statistical loss is at most `2^{−κ}`** (`κ ≥ 1`) when `εS`, `εU`, `εfl` are, times
`256^κ`, at most `2^{−2κ}`. -/
theorem statLoss_le (hκ : 1 ≤ κ) {εS εU εfl : ℝ≥0∞}
    (hS : εS * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹) (hU : εU * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹)
    (hfl : εfl * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹) :
    statLoss (S := setting (dims S κ)) (Wb := Wb (dims S κ)) (Pos := Pos κ) εS εU εfl ≤
      ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
  unfold statLoss
  have h1 := term_le hκ (delta1_mul_le S κ)
  have hT := term_le hκ (deltaT_mul_le S κ)
  have h5 := term_le hκ (delta5_mul_le S κ)
  exact eight_terms _ (term_le hκ hS) h1 (term_le hκ hfl) hT h5 hT (term_le hκ hS) (term_le hκ hU)

/-- The flooding distance of `hflood_floodRing` at `dims S κ` (`Bχ = 16`, `W = 2^{floodBits}`). -/
noncomputable def εflD : ℝ≥0∞ :=
  (floodCount (setting (dims S κ)) (Pos κ) : ℝ≥0∞) *
    ((((dims S κ).N * (Fintype.card (Wb (dims S κ)) * 16) : ℕ) : ℝ≥0∞) /
      ((2 ^ floodBits S κ : ℕ) : ℝ≥0∞))

/-- `statLoss_le` with the flooding distance `εflD`. -/
theorem statLoss_le_flood (hκ : 1 ≤ κ) {εS εU : ℝ≥0∞}
    (hS : εS * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹) (hU : εU * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹) :
    statLoss (S := setting (dims S κ)) (Wb := Wb (dims S κ)) (Pos := Pos κ) εS εU (εflD S κ) ≤
      ((2 : ℝ≥0∞) ^ κ)⁻¹ :=
  statLoss_le S κ hκ hS hU (flood_mul_le S κ hκ)

/-- The distance of `c` uniform-ish ring elements at `dims S κ` (`Samplers.closeTo_unifFamLaw`). -/
noncomputable def εunif (c : ℕ) : ℝ≥0∞ :=
  (c : ℝ≥0∞) * ((dims S κ).N * ((2 : ℝ≥0∞) ^ (dims S κ).K)⁻¹)

/-- **`statLoss_le` at the concrete distances**: `εS`, `εU` of `cS`, `cU ≤ 2^p` uniform-ish ring
elements (`p ≤ 1000 unit²`) and the flooding distance `εflD`. -/
theorem statLoss_le_unif (hκ : 1 ≤ κ) {cS cU p : ℕ} (hcS : cS ≤ 2 ^ p) (hcU : cU ≤ 2 ^ p)
    (hp : p ≤ 1000 * unit S κ ^ 2) :
    statLoss (S := setting (dims S κ)) (Wb := Wb (dims S κ)) (Pos := Pos κ) (εunif S κ cS)
        (εunif S κ cU) (εflD S κ) ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹ :=
  statLoss_le_flood S κ hκ (unif_mul_le S κ cS hcS (unif_room_of_le S κ hp))
    (unif_mul_le S κ cU hcU (unif_room_of_le S κ hp))

/-- **The form of `hloss`**: eventually, `statLoss ≤ 2^{−κ}` at the concrete distances, for counts
`cS κ`, `cU κ ≤ 2^{p κ}` with `p κ ≤ 1000 unit²` eventually. -/
theorem eventually_statLoss_le (cS cU p : ℕ → ℕ)
    (h : ∀ᶠ κ in atTop, cS κ ≤ 2 ^ p κ ∧ cU κ ≤ 2 ^ p κ ∧ p κ ≤ 1000 * unit S κ ^ 2) :
    ∀ᶠ κ in atTop,
      statLoss (S := setting (dims S κ)) (Wb := Wb (dims S κ)) (Pos := Pos κ) (εunif S κ (cS κ))
        (εunif S κ (cU κ)) (εflD S κ) ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
  filter_upwards [h, eventually_ge_atTop 1] with κ hκ h1
  exact statLoss_le_unif S κ h1 hκ.1 hκ.2.1 hκ.2.2

end AdvancedCryptography.ExpLUT.Bounds
