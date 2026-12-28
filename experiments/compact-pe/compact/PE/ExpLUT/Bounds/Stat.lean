import PE.ExpLUT.Bounds.Arith
import PE.ExpLUT.Hybrid3
import PE.ExpLUT.Hybrid5
import PE.ExpLUT.FloodBound

/-!
# The statistical distances of the game chain at `dims S κ`

Every distance of `PE.ExpLUT.GameChain` (`chain_real`, `chain_ideal`), at `D = dims S κ`, with
`Pos κ = Fin κ`, multiplied by `256^κ`, is at most `2^{−2κ}`:

* `delta1_mul_le`, `deltaT_mul_le`, `delta5_mul_le`: the leftover-hash distances `δ₁`, `δ_T`,
  `δ₅` (`lhl_le`: `P · √(A / 2^m) / 2 ≤ 2^{−e}` when `P ≤ 2^p`, `A ≤ 2^a`, `a + 2 (p + e) ≤ m`);
* `flood_mul_le`: the flooding distance `ε_fl` of `hflood_floodRing` for `χ = CBD(16)`
  (`Bχ = 16`), `W = 2^{floodBits}`, for `κ ≥ 1`;
* `unif_mul_le`: the distance `c · N · 2^{−K}` of `c` uniform-ish ring elements
  (`Samplers.closeTo_unifFamLaw`) for `c ≤ 2^p`, `p + E + 10κ ≤ K`.

Each bound is first proved generically in `D` (no instance is synthesized at a concrete `dims S κ`)
and then instantiated.
-/

namespace AdvancedCryptography.ExpLUT.Bounds

open SigabaNeo.Lattices Cslib Dim
open scoped ENNReal

/-! ### Generic real and extended-real bounds -/

/-- **The leftover-hash term**: `P · √(A · 2^{−m}) / 2 ≤ 2^{−e}` when `P ≤ 2^p`, `A ≤ 2^a` and
`a + 2 (p + e) ≤ m`. -/
theorem lhl_le (P A : ℕ) {p a m e : ℕ} (hP : P ≤ 2 ^ p) (hA : A ≤ 2 ^ a) (h : a + 2 * (p + e) ≤ m) :
    ENNReal.ofReal (P * (Real.sqrt (A * (2 ^ m : ℝ)⁻¹) / 2)) ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  have hA' : (A : ℝ) ≤ 2 ^ a := by exact_mod_cast hA
  have hP' : (P : ℝ) ≤ 2 ^ p := by exact_mod_cast hP
  have hm : (2 : ℝ) ^ m = 2 ^ a * ((2 : ℝ) ^ (p + e)) ^ 2 * 2 ^ (m - (a + 2 * (p + e))) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have h1 : (A : ℝ) * (2 ^ m)⁻¹ ≤ (((2 : ℝ) ^ (p + e))⁻¹) ^ 2 := by
    rw [hm, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_pow]
    have h2 : (1 : ℝ) ≤ 2 ^ (m - (a + 2 * (p + e))) := one_le_pow₀ (by norm_num)
    have h3 : (0 : ℝ) < ((2 : ℝ) ^ (p + e)) ^ 2 := by positivity
    calc (A : ℝ) ≤ 2 ^ a := hA'
      _ ≤ 2 ^ a * 2 ^ (m - (a + 2 * (p + e))) := le_mul_of_one_le_right (by positivity) h2
      _ = _ := by field_simp
  have hs : Real.sqrt (A * (2 ^ m : ℝ)⁻¹) ≤ ((2 : ℝ) ^ (p + e))⁻¹ :=
    (Real.sqrt_le_sqrt h1).trans (Real.sqrt_sq (by positivity)).le
  have hs0 : 0 ≤ Real.sqrt (A * (2 ^ m : ℝ)⁻¹) := Real.sqrt_nonneg _
  have hr : (P : ℝ) * (Real.sqrt (A * (2 ^ m : ℝ)⁻¹) / 2) ≤ ((2 : ℝ) ^ e)⁻¹ := by
    calc (P : ℝ) * (Real.sqrt (A * (2 ^ m : ℝ)⁻¹) / 2) ≤ 2 ^ p * ((2 : ℝ) ^ (p + e))⁻¹ := by
          gcongr
          · linarith
      _ = ((2 : ℝ) ^ e)⁻¹ := by
          rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine (ENNReal.ofReal_le_ofReal hr).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

/-- `c · X / 2^f ≤ 2^{−e}` when `c ≤ 2^p`, `X ≤ 2^x` and `p + x + e ≤ f`. -/
theorem count_div_le (c X : ℕ) {p x e f : ℕ} (hc : c ≤ 2 ^ p) (hX : X ≤ 2 ^ x)
    (h : p + x + e ≤ f) :
    (c : ℝ≥0∞) * ((X : ℝ≥0∞) / ((2 ^ f : ℕ) : ℝ≥0∞)) ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  have hcX : c * X ≤ 2 ^ (f - e) := pmono (pmul hc hX) (by omega)
  have hf : ((2 ^ f : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (f - e) * 2 ^ e := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]; push_cast; rfl
  rw [← mul_div_assoc, hf]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm ((2 : ℝ≥0∞) ^ (f - e)), ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
  exact_mod_cast hcX

/-- `c · (X · 2^{−f}) ≤ 2^{−e}` when `c ≤ 2^p`, `X ≤ 2^x` and `p + x + e ≤ f`. -/
theorem count_mul_inv_le (c X : ℕ) {p x e f : ℕ} (hc : c ≤ 2 ^ p) (hX : X ≤ 2 ^ x)
    (h : p + x + e ≤ f) :
    (c : ℝ≥0∞) * ((X : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ f)⁻¹) ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  have := count_div_le c X hc hX h
  rwa [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat] at this

/-- `d ≤ 2^{−10κ}` gives `d · 256^κ ≤ 2^{−2κ}`. -/
theorem mul256_le {d : ℝ≥0∞} (κ : ℕ) (h : d ≤ ((2 : ℝ≥0∞) ^ (10 * κ))⁻¹) :
    d * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ := by
  have h256 : (256 : ℝ≥0∞) ^ κ = 2 ^ (8 * κ) := by
    rw [pow_mul]; norm_num
  have h10 : ((2 : ℝ≥0∞) ^ (10 * κ))⁻¹ = ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ * ((2 : ℝ≥0∞) ^ (8 * κ))⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp), ← pow_add]; ring_nf
  calc d * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (10 * κ))⁻¹ * 2 ^ (8 * κ) := by rw [h256]; gcongr
    _ = ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ := by
      rw [h10, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-! ### Cardinalities, generic in `D` -/

/-- The flooded indices are counted by `floodCount`. -/
theorem card_PrI (D : Dims) (Pos : Type) [Fintype Pos] :
    Fintype.card (PrI (setting D) Pos) = floodCount (setting D) Pos := by
  rw [floodCount_eq]
  simp only [PrI, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Col, Dig]
  ring

theorem floodCount_shape (b k P y : ℕ) (hb : b ≤ k) (hk : k ≤ 2 ^ y) (hP : P ≤ 2 ^ y) :
    b * (2 * (2 * k) * k) * (2 * k) + P * (2 * k) + P * (2 * (2 * k) * k) * (2 * k) + 2 * k ≤
      2 ^ (4 * y + 5) := by
  have hY : 1 ≤ 2 ^ y := Nat.one_le_two_pow
  set Y := 2 ^ y
  have hb' : b ≤ Y := hb.trans hk
  have e : 2 ^ (4 * y + 5) = 32 * (Y * Y * Y * Y) := by
    rw [pow_add, pow_mul']; ring
  rw [e]
  have h1 : b * (2 * (2 * k) * k) * (2 * k) ≤ 8 * (Y * Y * Y * Y) := by
    calc b * (2 * (2 * k) * k) * (2 * k) = 8 * (b * k * k * k) := by ring
      _ ≤ 8 * (Y * Y * Y * Y) := by gcongr
  have h3 : P * (2 * (2 * k) * k) * (2 * k) ≤ 8 * (Y * Y * Y * Y) := by
    calc P * (2 * (2 * k) * k) * (2 * k) = 8 * (P * k * k * k) := by ring
      _ ≤ 8 * (Y * Y * Y * Y) := by gcongr
  have hYY : Y ≤ Y * Y * Y * Y := by
    calc Y = Y * 1 * 1 * 1 := by ring
      _ ≤ Y * Y * Y * Y := by gcongr
  have hYY2 : Y * Y ≤ Y * Y * Y * Y := by
    calc Y * Y = Y * Y * 1 * 1 := by ring
      _ ≤ Y * Y * Y * Y := by gcongr
  have h2 : P * (2 * k) ≤ 2 * (Y * Y) := by
    calc P * (2 * k) = 2 * (P * k) := by ring
      _ ≤ 2 * (Y * Y) := by gcongr
  omega

theorem floodCount_le (D : Dims) (Pos : Type) [Fintype Pos] {y : ℕ} (hK : D.K ≤ 2 ^ y)
    (hP : Fintype.card Pos ≤ 2 ^ y) : floodCount (setting D) Pos ≤ 2 ^ (4 * y + 5) := by
  rw [floodCount_eq, setting_b, setting_τ]
  exact floodCount_shape _ _ _ _ D.hb hK hP

theorem card_fun_Rg_le (D : Dims) (r : ℕ) :
    Fintype.card (Fin r → Rg D) ≤ 2 ^ (r * (D.K * D.N)) := by
  rw [Fintype.card_fun, Fintype.card_fin, mul_comm r, pow_mul]
  exact Nat.pow_le_pow_left (card_Rg_le D) _

/-! ### The distances, generic in `D` -/

theorem delta1_le_D (D : Dims) (Pos : Type) [Fintype Pos] {p e : ℕ}
    (hP : Fintype.card (PrI (setting D) Pos) ≤ 2 ^ p) (h : 2 * (D.K * D.N) + 2 * (p + e) ≤ D.mb) :
    delta1 (setting D) (Wb D) Pos ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  unfold delta1
  exact lhl_le _ _ hP (card_fun_Rg_le D 2) (by rw [Fintype.card_fin]; exact h)

theorem delta5_le_D (D : Dims) (Pos : Type) [Fintype Pos] {p e : ℕ}
    (hP : Fintype.card (PrI (setting D) Pos) ≤ 2 ^ p) (h : 3 * (D.K * D.N) + 2 * (p + e) ≤ D.mb) :
    delta5 (setting D) (Wb D) Pos ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  unfold delta5
  exact lhl_le _ _ hP (card_fun_Rg_le D 3) (by rw [Fintype.card_fin]; exact h)

theorem deltaT_le_D (D : Dims) {p e : ℕ} (hP : D.K ≤ 2 ^ p)
    (h : 2 * (D.K * D.N) + 2 * (p + e) ≤ D.mb) :
    deltaT (setting D) (Wb D) ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  unfold deltaT
  exact lhl_le _ _ (by rw [Fintype.card_fin]; exact hP) (card_fun_Rg_le D 2)
    (by rw [Fintype.card_fin]; exact h)

/-! ### At `dims S κ` -/

variable (S κ : ℕ)

theorem sixteen_kappa_le_unit : 16 * κ + 16 ≤ unit S κ := by
  rw [unit_eq]
  have := sixteen_le_X S
  nlinarith

theorem card_PrI_le :
    Fintype.card (PrI (setting (dims S κ)) (Pos κ)) ≤ 2 ^ (12 * E S κ + 5) := by
  rw [card_PrI]
  have h := floodCount_le (dims S κ) (Pos κ) (y := 3 * E S κ) (K_le S κ)
    (by rw [Fintype.card_fin]; exact pmono (kappa_le S κ) (by omega))
  rwa [show 4 * (3 * E S κ) + 5 = 12 * E S κ + 5 by ring] at h

theorem mb_eq : (dims S κ).mb = 3 * ((dims S κ).K * (dims S κ).N) + 408 * unit S κ := by
  show 3 * (2 ^ ringExp S κ * modBits S κ) + 408 * unit S κ = _
  show _ = 3 * (modBits S κ * 2 ^ ringExp S κ) + _
  ring

theorem lhl_room :
    2 * (12 * E S κ + 5 + 10 * κ) ≤ 408 * unit S κ := by
  have h1 := E_le_unit S κ
  have h2 := sixteen_kappa_le_unit S κ
  omega

/-- **`δ₁ · 256^κ ≤ 2^{−2κ}`.** -/
theorem delta1_mul_le :
    delta1 (setting (dims S κ)) (Wb (dims S κ)) (Pos κ) * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ :=
  mul256_le κ (delta1_le_D (dims S κ) (Pos κ) (card_PrI_le S κ)
    (by rw [mb_eq]; have := lhl_room S κ; omega))

/-- **`δ₅ · 256^κ ≤ 2^{−2κ}`.** -/
theorem delta5_mul_le :
    delta5 (setting (dims S κ)) (Wb (dims S κ)) (Pos κ) * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ :=
  mul256_le κ (delta5_le_D (dims S κ) (Pos κ) (card_PrI_le S κ)
    (by rw [mb_eq]; have := lhl_room S κ; omega))

/-- **`δ_T · 256^κ ≤ 2^{−2κ}`.** -/
theorem deltaT_mul_le :
    deltaT (setting (dims S κ)) (Wb (dims S κ)) * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ :=
  mul256_le κ (deltaT_le_D (dims S κ) (pmono (K_le S κ) (by omega : 3 * E S κ ≤ 12 * E S κ + 5))
    (by rw [mb_eq]; have := lhl_room S κ; omega))

theorem flood_room (hκ : 1 ≤ κ) :
    12 * E S κ + 5 + (E S κ + (5 * E S κ + 4)) + 10 * κ ≤ floodBits S κ := by
  show _ ≤ 16 * unit S κ
  have hl := lc_le κ
  have hX := sixteen_le_X S
  have h1 : X S ≤ X S * κ := Nat.le_mul_of_pos_right _ hκ
  have h2 : 16 * κ ≤ X S * κ := Nat.mul_le_mul_right _ hX
  rw [unit_eq]
  unfold E
  nlinarith

/-- **`ε_fl · 256^κ ≤ 2^{−2κ}`**: the flooding distance of `hflood_floodRing` for `χ = CBD(16)`
(`Bχ = 16`) and `W = 2^{floodBits}`, for `κ ≥ 1`. -/
theorem flood_mul_le (hκ : 1 ≤ κ) :
    (floodCount (setting (dims S κ)) (Pos κ) : ℝ≥0∞) *
        ((((dims S κ).N * (Fintype.card (Wb (dims S κ)) * 16) : ℕ) : ℝ≥0∞) /
          ((2 ^ floodBits S κ : ℕ) : ℝ≥0∞)) * 256 ^ κ ≤ ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ := by
  refine mul256_le κ (count_div_le _ _ (p := 12 * E S κ + 5) (x := E S κ + (5 * E S κ + 4))
    (by rw [← card_PrI]; exact card_PrI_le S κ) ?_ (flood_room S κ hκ))
  rw [Fintype.card_fin]
  exact pmul (N_le S κ) (pmul (mb_le S κ) (by norm_num : 16 ≤ 2 ^ 4))

/-- **The uniform-ish distance**: `c` independent ring elements from `Samplers.unifRingLaw` are
within `c · N · 2^{−K}` of uniform (`Samplers.closeTo_unifFamLaw`); times `256^κ` this is at most
`2^{−2κ}` when `c ≤ 2^p` and `p + E + 10κ ≤ K` (`K = 8 volume`). -/
theorem unif_mul_le (c : ℕ) {p : ℕ} (hc : c ≤ 2 ^ p) (hp : p + E S κ + 10 * κ ≤ (dims S κ).K) :
    (c : ℝ≥0∞) * ((dims S κ).N * ((2 : ℝ≥0∞) ^ (dims S κ).K)⁻¹) * 256 ^ κ ≤
      ((2 : ℝ≥0∞) ^ (2 * κ))⁻¹ :=
  mul256_le κ (count_mul_inv_le c _ hc (N_le S κ) hp)

/-- A sufficient condition for `unif_mul_le`: `p ≤ 6 volume`. -/
theorem unif_room_of_le {p : ℕ} (hp : p ≤ 6 * volume S κ) :
    p + E S κ + 10 * κ ≤ (dims S κ).K := by
  show _ ≤ 8 * volume S κ
  have h1 := E_le_unit S κ
  have h2 := sixteen_kappa_le_unit S κ
  have := room S κ
  omega

end AdvancedCryptography.ExpLUT.Bounds
