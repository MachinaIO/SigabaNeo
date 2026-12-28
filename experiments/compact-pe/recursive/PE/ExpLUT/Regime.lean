import PE.ExpLUT.Regime.Bridge
import PE.ExpLUT.Bounds.Arith
import SigabaNeoStd.Lattices.Regimes

/-!
# The circular Ring-LWE regime of ExpLUT

For `S` states, `regime S : CircularRingLWERegime` is the frozen regime of the reduction at
`dims S κ`:

* `logN = ringExp S κ` (`N = 2^{addr S + 1} · 4^ℓ · 2^{⌈log₂(ℓ+1)⌉}, ℓ = ⌈log₂(κ+1)⌉`), `q = 2^K − 1` with
  `K = modBits S κ = 8 unit E`, `τ = K`, `J = Bridge.jList (dims S κ)` (`2 · addr S` indices),
  `m = Bridge.mCirc (dims S κ) = m̄ + K + 1 + 2 K addr S`, `η = 16`, `CBD` secrets;
* **`params_eq`**: `(regime S).params κ = Bridge.circP (dims S κ)`, so that
  **`realLaw_eq`** / **`idealLaw_eq`**: the registry's real / uniform words at `(regime S).params κ`
  are the encodings `Bridge.enc` of `circReal … (χs S κ) (χe S κ)` / `circUnif` (with the decoder
  `Bridge.decode`, `Bridge.decode_enc`, and `realLaw_bind_decode` / `idealLaw_bind_decode`);
* the profile (`profile S`, with `W = 2^{addr S}`, `X = addr S + 16`):
  `dim = N ∈ [2W, 32W] κ² log₂ κ`; `log₂ q, log₂(q/√8) ∈ [8 X, 32 X²] κ log₂ κ`; `η = 16`;
  `log₂(samples) ∈ [5, 9] log₂ κ`; and **`fits`**.
-/

namespace AdvancedCryptography.ExpLUT.Regime

open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.Regimes Filter Dim Bounds

variable (S : ℕ)

/-! ### Natural-number estimates (for `κ ≥ 1`) -/

section Nat

variable (κ : ℕ)

theorem pow_lc_le (hκ : 1 ≤ κ) : 2 ^ lc κ ≤ 2 * κ := by
  have h1 : 1 < κ + 1 := by omega
  have hlt : 2 ^ (lc κ).pred < κ + 1 := Nat.pow_pred_clog_lt_self (by norm_num) h1
  have hpos : 0 < lc κ := Nat.clog_pos (by norm_num) h1
  have hs : (lc κ).pred + 1 = lc κ := Nat.succ_pred_eq_of_pos hpos
  have : 2 ^ lc κ = 2 * 2 ^ (lc κ).pred := by rw [← pow_succ', hs]
  omega

theorem N_eq : (dims S κ).N =
    2 ^ (addr S + 1) * (2 ^ lc κ) ^ 2 * 2 ^ lc (lc κ) := by
  show 2 ^ ringExp S κ = _
  unfold ringExp lc
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

theorem N_lo : 2 ^ (addr S + 1) * κ ^ 2 * (lc κ + 1) ≤ (dims S κ).N := by
  rw [N_eq]
  have h : κ ≤ 2 ^ lc κ := by have := succ_le_pow_lc κ; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
    (succ_le_pow_lc _)

theorem N_hi_log (hκ : 1 ≤ κ) :
    (dims S κ).N ≤ 2 ^ (addr S + 4) * κ ^ 2 * lc κ := by
  rw [N_eq]
  have hp : 1 ≤ lc κ := Nat.clog_pos (by decide) (by omega)
  have h1 := pow_lc_le κ hκ
  have h2 := pow_lc_le (lc κ) hp
  calc _ ≤ 2 ^ (addr S + 1) * (2 * κ) ^ 2 * (2 * lc κ) := by gcongr
    _ = _ := by ring

theorem N_hi (hκ : 1 ≤ κ) : (dims S κ).N ≤ 2 ^ (addr S + 4) * κ ^ 3 :=
  (N_hi_log S κ hκ).trans (by
    rw [pow_succ κ 2, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (lc_le κ))

theorem K_eq : (dims S κ).K = 8 * (X S * (κ + 1) * (X S + 4 * lc κ)) := rfl

theorem K_lo : κ ≤ (dims S κ).K := by
  refine le_trans ?_ (unit_le_modBits S κ)
  rw [unit_eq]
  have := sixteen_le_X S
  nlinarith

theorem K_ge : 8 ≤ (dims S κ).K := by
  show 8 ≤ 8 * volume S κ
  have := sixteen_le_volume S κ
  omega

/-- A coarse upper bound used only for the count of samples. -/
theorem K_hi (hκ : 1 ≤ κ) : (dims S κ).K ≤ 32 * X S ^ 2 * κ ^ 2 := by
  have hE := E_le_unit S κ
  have hu : unit S κ ≤ X S * (2 * κ) := by rw [unit_eq]; gcongr; omega
  calc (dims S κ).K = 8 * (unit S κ * E S κ) := rfl
    _ ≤ 8 * (X S * (2 * κ) * (X S * (2 * κ))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hu (hE.trans hu))
    _ = 32 * X S ^ 2 * κ ^ 2 := by ring

/-- The scalar samples of the regime: `(m + τ |J|) · N`. -/
noncomputable def samples : ℕ :=
  (Bridge.mCirc (dims S κ) + (dims S κ).K * (Bridge.jList (dims S κ)).length) * (dims S κ).N

theorem samples_eq : samples S κ =
    ((3 * ((dims S κ).K * (dims S κ).N) + 408 * unit S κ) + (dims S κ).K + 1 +
      (dims S κ).K * (addr S * 2) + (dims S κ).K * (addr S * 2)) * (dims S κ).N := by
  unfold samples Bridge.mCirc
  rw [Bridge.length_jList]
  show ((3 * (2 ^ ringExp S κ * modBits S κ) + 408 * unit S κ) + modBits S κ + 1 +
      modBits S κ * (addr S * 2) + modBits S κ * (addr S * 2)) * 2 ^ ringExp S κ =
    ((3 * (modBits S κ * 2 ^ ringExp S κ) + 408 * unit S κ) + modBits S κ + 1 +
      modBits S κ * (addr S * 2) + modBits S κ * (addr S * 2)) * 2 ^ ringExp S κ
  ring

theorem samples_lo : κ ^ 5 ≤ samples S κ := by
  rw [samples_eq]
  have hN : κ ^ 2 ≤ (dims S κ).N :=
    le_trans (Nat.le_mul_of_pos_left _ (by positivity))
      (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (N_lo S κ))
  have hK := K_lo S κ
  calc κ ^ 5 = κ * κ ^ 2 * κ ^ 2 := by ring
    _ ≤ (dims S κ).K * (dims S κ).N * (dims S κ).N := by gcongr
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- The constant of the upper estimate of the samples. -/
def cS : ℕ :=
  (3 * (32 * X S ^ 2 * 2 ^ (addr S + 4)) + 816 * X S + 32 * X S ^ 2 + 1 +
    4 * addr S * (32 * X S ^ 2)) * 2 ^ (addr S + 4)

theorem samples_hi (hκ : 1 ≤ κ) : samples S κ ≤ cS S * κ ^ 8 := by
  rw [samples_eq]
  set N := (dims S κ).N
  set K := (dims S κ).K
  set c1 := 2 ^ (addr S + 4)
  set c2 := 32 * X S ^ 2
  have hN : N ≤ c1 * κ ^ 3 := N_hi S κ hκ
  have hK : K ≤ c2 * κ ^ 2 := K_hi S κ hκ
  have hu : unit S κ ≤ 2 * X S * κ := by
    rw [unit_eq]; nlinarith
  have h1 : 1 ≤ κ ^ 2 := Nat.one_le_pow _ _ hκ
  have h2 : κ ^ 2 ≤ κ ^ 5 := Nat.pow_le_pow_right hκ (by norm_num)
  have h0 : κ ≤ κ ^ 5 := by
    calc κ = κ ^ 1 := (pow_one κ).symm
      _ ≤ κ ^ 5 := Nat.pow_le_pow_right hκ (by norm_num)
  have hrows : 3 * (K * N) + 408 * unit S κ + K + 1 + K * (addr S * 2) + K * (addr S * 2) ≤
      (3 * (c2 * c1) + 816 * X S + c2 + 1 + 4 * addr S * c2) * κ ^ 5 := by
    have e1 : 3 * (K * N) ≤ 3 * (c2 * c1) * κ ^ 5 := by
      calc 3 * (K * N) ≤ 3 * ((c2 * κ ^ 2) * (c1 * κ ^ 3)) := by gcongr
        _ = 3 * (c2 * c1) * κ ^ 5 := by ring
    have e2 : 408 * unit S κ ≤ 816 * X S * κ ^ 5 := by
      calc 408 * unit S κ ≤ 408 * (2 * X S * κ) := by gcongr
        _ = 816 * X S * κ := by ring
        _ ≤ 816 * X S * κ ^ 5 := by gcongr
    have e3 : K ≤ c2 * κ ^ 5 := hK.trans (by gcongr)
    have e4 : 1 ≤ κ ^ 5 := h1.trans h2
    have e5 : K * (addr S * 2) + K * (addr S * 2) ≤ 4 * addr S * c2 * κ ^ 5 := by
      calc K * (addr S * 2) + K * (addr S * 2) = 4 * addr S * K := by ring
        _ ≤ 4 * addr S * (c2 * κ ^ 5) := by gcongr
        _ = 4 * addr S * c2 * κ ^ 5 := by ring
    have : (3 * (c2 * c1) + 816 * X S + c2 + 1 + 4 * addr S * c2) * κ ^ 5 =
        3 * (c2 * c1) * κ ^ 5 + 816 * X S * κ ^ 5 + c2 * κ ^ 5 + κ ^ 5 + 4 * addr S * c2 * κ ^ 5 := by
      ring
    omega
  calc _ ≤ (3 * (c2 * c1) + 816 * X S + c2 + 1 + 4 * addr S * c2) * κ ^ 5 * (c1 * κ ^ 3) := by
        gcongr
    _ = cS S * κ ^ 8 := by unfold cS; ring

theorem samples_hi' (hκ : cS S ≤ κ) (h1 : 1 ≤ κ) : samples S κ ≤ κ ^ 9 :=
  (samples_hi S κ h1).trans (by
    calc cS S * κ ^ 8 ≤ κ * κ ^ 8 := Nat.mul_le_mul_right _ hκ
      _ = κ ^ 9 := by ring)

end Nat

/-! ### The regime -/

/-- The profile of `regime S` (`W = 2^{addr S}`, `X = addr S + 16`). -/
def profile : LatticeProfile where
  dim := ⟨2 ^ (addr S + 1), 2 ^ (addr S + 5), 2, 1, by positivity,
    by gcongr <;> norm_num⟩
  logq := ⟨8 * X S, 32 * X S ^ 2, 1, 1,
    by have := sixteen_le_X S; positivity, by
      have : (16 : ℚ) ≤ X S := by exact_mod_cast sixteen_le_X S
      nlinarith⟩
  eta := Band.exact 16 0 0 (by norm_num)
  logRatio := ⟨8 * X S, 32 * X S ^ 2, 1, 1,
    by have := sixteen_le_X S; positivity, by
      have : (16 : ℚ) ≤ X S := by exact_mod_cast sixteen_le_X S
      nlinarith⟩
  logSamples := ⟨5, 9, 0, 1, by norm_num, by norm_num⟩
  dim_growing := Or.inl (by norm_num)

theorem eval_11 (a : ℚ) (h : 0 < a) (κ : ℕ) :
    (⟨a, 1, 1, h⟩ : Mono).eval κ = (a : ℝ) * κ * Real.logb 2 κ := by
  simp only [Mono.eval, Rat.cast_one, Real.rpow_one]

theorem eval_21 (a : ℚ) (h : 0 < a) (κ : ℕ) :
    (⟨a, 2, 1, h⟩ : Mono).eval κ = (a : ℝ) * (κ : ℝ) ^ 2 * Real.logb 2 κ := by
  unfold Mono.eval
  simp only [Rat.cast_ofNat, Rat.cast_one, Real.rpow_one]
  rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem eval_00 (a : ℚ) (h : 0 < a) (κ : ℕ) : (⟨a, 0, 0, h⟩ : Mono).eval κ = (a : ℝ) := by
  unfold Mono.eval
  simp only [Rat.cast_zero, Real.rpow_zero, mul_one]

theorem eval_01 (a : ℚ) (h : 0 < a) (κ : ℕ) :
    (⟨a, 0, 1, h⟩ : Mono).eval κ = (a : ℝ) * Real.logb 2 κ := by
  unfold Mono.eval
  simp only [Rat.cast_zero, Rat.cast_one, Real.rpow_zero, Real.rpow_one, mul_one]

theorem logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- The ceiling in the log factor costs at most one extra bit for integral `κ ≥ 2`. -/
theorem lc_bounds (κ : ℕ) (hκ : 2 ≤ κ) :
    1 ≤ Real.logb 2 κ ∧ Real.logb 2 κ ≤ lc κ ∧ (lc κ : ℝ) ≤ Real.logb 2 κ + 1 := by
  have hk : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hp : (0 : ℝ) < κ := by linarith
  have hlog : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hlog]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hk
  · rw [← logb_two_pow (lc κ)]
    exact Real.logb_le_logb_of_le (by norm_num) hp
      (by exact_mod_cast (show κ ≤ 2 ^ lc κ by have := succ_le_pow_lc κ; omega))
  · calc (lc κ : ℝ) = Real.logb 2 ((2 : ℝ) ^ lc κ) := (logb_two_pow _).symm
      _ ≤ Real.logb 2 (2 * (κ : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (by exact_mod_cast pow_lc_le κ (by omega))
      _ = _ := by rw [Real.logb_mul (by norm_num) hp.ne', hlog, add_comm]

/-- The sharp growth of the modulus, reserving three bits for the noise ratio. -/
theorem K_log_bounds (κ : ℕ) (hκ : 2 ≤ κ) :
    8 * (X S : ℝ) * κ * Real.logb 2 κ + 3 ≤ (modBits S κ : ℝ) ∧
      (modBits S κ : ℝ) ≤ 32 * (X S : ℝ) ^ 2 * κ * Real.logb 2 κ := by
  obtain ⟨h1, hlo, hhi⟩ := lc_bounds κ hκ
  have hx : (16 : ℝ) ≤ X S := by exact_mod_cast sixteen_le_X S
  have hk : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hu : (κ : ℝ) + 1 ≤ 2 * κ := by linarith
  have hml : Real.logb 2 κ + 1 ≤ (X S : ℝ) + 4 * lc κ := by linarith
  have hmh : (X S : ℝ) + 4 * lc κ ≤ 2 * X S * Real.logb 2 κ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h1)]
  have hprod : 32 ≤ (X S : ℝ) * κ := by nlinarith
  rw [← show (dims S κ).K = modBits S κ from rfl, K_eq]
  push_cast
  constructor
  · calc _ ≤ 8 * ((X S : ℝ) * κ * (Real.logb 2 κ + 1)) := by nlinarith
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ 8 * ((X S : ℝ) * (2 * κ) * (2 * X S * Real.logb 2 κ)) := by gcongr
      _ = _ := by ring

/-- `log₂ q ∈ [K − 1, K]`. -/
theorem logb_q (K : ℕ) (hK : 1 ≤ K) :
    ((K - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((2 ^ K - 1 : ℕ) : ℝ) ∧
      Real.logb 2 ((2 ^ K - 1 : ℕ) : ℝ) ≤ K := by
  have h1 : 2 ^ (K - 1) ≤ 2 ^ K - 1 := by
    have : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
    have : 1 ≤ 2 ^ (K - 1) := Nat.one_le_two_pow
    omega
  have h2 : 2 ^ K - 1 ≤ 2 ^ K := Nat.sub_le _ _
  have hpos : (0 : ℝ) < ((2 ^ (K - 1) : ℕ) : ℝ) := by positivity
  constructor
  · calc ((K - 1 : ℕ) : ℝ) = Real.logb 2 ((2 ^ (K - 1) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_pow]
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast h1)
  · calc Real.logb 2 ((2 ^ K - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((2 ^ K : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (hpos.trans_le (by exact_mod_cast h1))
            (by exact_mod_cast h2)
      _ = K := by rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_pow]

theorem cbdWidth_16 : cbdWidth 16 = Real.sqrt 8 := by
  unfold cbdWidth; norm_num

theorem logb_sqrt8 : 0 ≤ Real.logb 2 (Real.sqrt 8) ∧ Real.logb 2 (Real.sqrt 8) ≤ 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 8 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h4 : Real.sqrt 8 ≤ 4 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  constructor
  · exact Real.logb_nonneg (by norm_num) h1
  · calc Real.logb 2 (Real.sqrt 8) ≤ Real.logb 2 4 :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) h4
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_two_pow]; norm_num

/-- `log₂ (q / √8) ∈ [K − 3, K]`. -/
theorem logb_ratio (K : ℕ) (hK : 1 ≤ K) :
    ((K - 1 : ℕ) : ℝ) - 2 ≤ Real.logb 2 (((2 ^ K - 1 : ℕ) : ℝ) / Real.sqrt 8) ∧
      Real.logb 2 (((2 ^ K - 1 : ℕ) : ℝ) / Real.sqrt 8) ≤ K := by
  have hq : ((2 ^ K - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 ^ K - 1 := by
      have : 2 ≤ 2 ^ K := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
      omega
    positivity
  have hs : Real.sqrt 8 ≠ 0 := by positivity
  rw [Real.logb_div hq hs]
  obtain ⟨a1, a2⟩ := logb_q K hK
  obtain ⟨b1, b2⟩ := logb_sqrt8
  constructor <;> linarith

/-- **The regime** of the reduction for `S` states. -/
noncomputable def regime : CircularRingLWERegime where
  logN κ := ringExp S κ
  logN_pos κ := by unfold ringExp; omega
  m κ := Bridge.mCirc (dims S κ)
  J κ := Bridge.jList (dims S κ)
  τ κ := modBits S κ
  rows_pos κ := by unfold Bridge.mCirc; omega
  q κ := 2 ^ modBits S κ - 1
  q_ge κ := (dims S κ).one_lt_q
  η _ := 16
  η_pos _ := by norm_num
  secretMode := .cbd
  profile := profile S
  fits := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · -- dim
      refine eventually_atTop.2 ⟨2, fun κ hκ => ?_⟩
      simp only [Band.loMono, Band.hiMono, profile]
      rw [eval_21, eval_21]
      obtain ⟨hpos, hlo, hhi⟩ := lc_bounds κ hκ
      have h1 := N_lo S κ
      have h2 := N_hi_log S κ (by omega)
      push_cast
      constructor
      · calc _ ≤ (2 : ℝ) ^ (addr S + 1) * κ ^ 2 * ((lc κ : ℝ) + 1) := by
                gcongr; linarith
            _ ≤ _ := by exact_mod_cast h1
      · calc _ ≤ (2 : ℝ) ^ (addr S + 4) * κ ^ 2 * (lc κ : ℝ) := by exact_mod_cast h2
            _ ≤ (2 : ℝ) ^ (addr S + 4) * κ ^ 2 * (2 * Real.logb 2 κ) := by
                gcongr; linarith
            _ = _ := by ring
    · -- log q
      refine eventually_atTop.2 ⟨2, fun κ hκ => ?_⟩
      simp only [Band.loMono, Band.hiMono, profile]
      rw [eval_11, eval_11]
      obtain ⟨hlo, hhi⟩ := K_log_bounds S κ hκ
      have hK : 1 ≤ modBits S κ := le_trans (by norm_num) (two_le_modBits S κ)
      obtain ⟨a1, a2⟩ := logb_q (modBits S κ) hK
      have hpred : ((modBits S κ - 1 : ℕ) : ℝ) + 1 = (modBits S κ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hK
      push_cast
      constructor <;> linarith
    · -- η
      exact Eventually.of_forall fun κ => by
        simp only [Band.loMono, Band.hiMono, profile, Band.exact]
        simp [Mono.eval]
    · -- log ratio
      refine eventually_atTop.2 ⟨2, fun κ hκ => ?_⟩
      simp only [Band.loMono, Band.hiMono, profile]
      rw [eval_11, eval_11, cbdWidth_16]
      obtain ⟨hlo, hhi⟩ := K_log_bounds S κ hκ
      have hK : 1 ≤ modBits S κ := le_trans (by norm_num) (two_le_modBits S κ)
      obtain ⟨a1, a2⟩ := logb_ratio (modBits S κ) hK
      have hpred : ((modBits S κ - 1 : ℕ) : ℝ) + 1 = (modBits S κ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hK
      push_cast
      constructor <;> linarith
    · -- log samples
      refine eventually_atTop.2 ⟨cS S + 1, fun κ hκ => ?_⟩
      simp only [Band.loMono, Band.hiMono, profile]
      rw [eval_01, eval_01]
      have h1 : 1 ≤ κ := by omega
      have hlo := samples_lo S κ
      have hhi := samples_hi' S κ (by omega) h1
      have hκpos : (0 : ℝ) < κ := by exact_mod_cast h1
      rw [show ((Bridge.mCirc (dims S κ) + modBits S κ * (Bridge.jList (dims S κ)).length) *
          2 ^ ringExp S κ : ℕ) = samples S κ from rfl]
      have l6 : Real.logb 2 ((κ : ℝ) ^ 5) ≤ Real.logb 2 (samples S κ : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hlo)
      have l7 : Real.logb 2 (samples S κ : ℝ) ≤ Real.logb 2 ((κ : ℝ) ^ 9) :=
        Real.logb_le_logb_of_le (by norm_num)
          (lt_of_lt_of_le (by positivity) (by exact_mod_cast hlo : ((κ : ℝ) ^ 5) ≤ _))
          (by exact_mod_cast hhi)
      rw [Real.logb_pow] at l6 l7
      push_cast at l6 l7 ⊢
      constructor <;> linarith
    · -- `σ ≤ q / 2`
      refine Eventually.of_forall fun κ => ?_
      show 1 ≤ Real.logb 2 (((2 ^ modBits S κ - 1 : ℕ) : ℝ) / cbdWidth 16)
      rw [cbdWidth_16]
      obtain ⟨a1, -⟩ := logb_ratio (modBits S κ)
        (by have := (dims S κ).hK; exact le_trans (by norm_num) this)
      have c1 : (3 : ℝ) ≤ ((modBits S κ - 1 : ℕ) : ℝ) := by
        have h := K_ge S κ
        have : 3 ≤ modBits S κ - 1 := by
          have : (dims S κ).K = modBits S κ := rfl
          omega
        exact_mod_cast this
      linarith

/-! ### The regime is the reduction's circular Ring-LWE -/

variable (κ : ℕ)

theorem params_eq : (regime S).params κ = Bridge.circP (dims S κ) := rfl

/-- **The registry's real words** are the encoded real instances of the reduction, with the laws
of `Samplers` (`χs = χe = CBD(16)`). -/
theorem realLaw_eq :
    CircularRingLWE.realLaw ((regime S).params κ) =
      (circReal (setting (dims S κ)) (Wb (dims S κ)) (Jh (dims S κ)) (helperMap (dims S κ))
        (Samplers.χs S κ) (Samplers.χe S κ)).map (Bridge.enc (dims S κ)) :=
  Bridge.realLaw_circP (dims S κ)

/-- **The registry's uniform words** are the encoded uniform instances of the reduction. -/
theorem idealLaw_eq :
    CircularRingLWE.idealLaw ((regime S).params κ) =
      (circUnif (setting (dims S κ)) (Wb (dims S κ)) (Jh (dims S κ))).map
        (Bridge.enc (dims S κ)) :=
  Bridge.idealLaw_circP (dims S κ)

end AdvancedCryptography.ExpLUT.Regime
