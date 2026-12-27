import SigabaNeoStd.Lattices.Regimes

/-!
# Concrete and opaque-parameterized test regimes for `AssumptionLedger.Tests`
-/

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.Regimes Filter

/-- Subexponential-modulus Ring-LWE profile (`N ≈ κ`, `log₂ q ≈ √κ`, `η = 2`, `m = 2(κ + 1)`). -/
def standardProfile : LatticeProfile where
  dim := { lo := 1 / 2, hi := 1, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logq := { lo := 1, hi := 2, d := 1 / 2, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  eta := { lo := 2, hi := 2, d := 0, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logRatio := { lo := 1, hi := 2, d := 1 / 2, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logSamples := { lo := 2, hi := 3, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  dim_growing := Or.inl (by norm_num)

private theorem cbdWidth_two : cbdWidth 2 = 1 := by
  unfold cbdWidth
  norm_num

private theorem logb_two_pow (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- Concrete kernel-verified `RingLWERegime` (`N = 2^{⌊log₂ κ⌋}`, `q = 2^{⌊√κ⌋ + 1}`, `η = 2`,
`m = 2(κ + 1)`). -/
noncomputable def standardRingRegime : RingLWERegime where
  logN κ := max 1 (Nat.log 2 κ)
  logN_pos _ := le_max_left 1 _
  m κ := 2 * (κ + 1)
  m_pos _ := by omega
  q κ := 2 ^ (Nat.sqrt κ + 1)
  q_ge κ := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (Nat.sqrt κ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  η _ := 2
  η_pos _ := by decide
  secretMode := .cbd
  profile := standardProfile
  fits := by
    have hall : ∀ᶠ κ : ℕ in atTop,
        (standardProfile.dim.loMono.eval κ ≤ ((2 ^ max 1 (Nat.log 2 κ) : ℕ) : ℝ) ∧
          ((2 ^ max 1 (Nat.log 2 κ) : ℕ) : ℝ) ≤ standardProfile.dim.hiMono.eval κ) ∧
        (standardProfile.logq.loMono.eval κ ≤ Real.logb 2 ((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) ∧
          Real.logb 2 ((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) ≤ standardProfile.logq.hiMono.eval κ) ∧
        (standardProfile.eta.loMono.eval κ ≤ (2 : ℝ) ∧
          (2 : ℝ) ≤ standardProfile.eta.hiMono.eval κ) ∧
        (standardProfile.logRatio.loMono.eval κ ≤
            Real.logb 2 (((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) / cbdWidth 2) ∧
          Real.logb 2 (((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) / cbdWidth 2) ≤
            standardProfile.logRatio.hiMono.eval κ) ∧
        (standardProfile.logSamples.loMono.eval κ ≤
            Real.logb 2 ((2 * (κ + 1) * 2 ^ max 1 (Nat.log 2 κ) : ℕ) : ℝ) ∧
          Real.logb 2 ((2 * (κ + 1) * 2 ^ max 1 (Nat.log 2 κ) : ℕ) : ℝ) ≤
            standardProfile.logSamples.hiMono.eval κ) ∧
        1 ≤ Real.logb 2 (((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) / cbdWidth 2) := by
      filter_upwards [eventually_ge_atTop 4] with κ hκ
      have hlog_ge1 : 1 ≤ Nat.log 2 κ := Nat.log_pos (by decide : 1 < 2) (by omega)
      have hmax : max 1 (Nat.log 2 κ) = Nat.log 2 κ := max_eq_right hlog_ge1
      have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
      have hpow_le : 2 ^ Nat.log 2 κ ≤ κ := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : κ < 2 ^ (Nat.log 2 κ + 1) := Nat.lt_pow_succ_log_self (by decide) κ
      have hdim_lo : (1 / 2 : ℝ) * (κ : ℝ) ≤ ((2 ^ Nat.log 2 κ : ℕ) : ℝ) := by
        have hcast : (κ : ℝ) < ((2 ^ (Nat.log 2 κ + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_pow
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at hcast
        linarith
      have hdim_hi : ((2 ^ Nat.log 2 κ : ℕ) : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hpow_le
      have hsqrt_lo : (κ : ℝ) ^ (1 / 2 : ℝ) ≤ ((Nat.sqrt κ + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have hlt : (κ : ℝ) ≤ ((Nat.sqrt κ + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]
          exact_mod_cast (Nat.lt_succ_sqrt κ).le
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hlt⟩
      have hsqrt_hi : ((Nat.sqrt κ + 1 : ℕ) : ℝ) ≤ 2 * (κ : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have h1 : ((Nat.sqrt κ : ℕ) : ℝ) ≤ Real.sqrt κ :=
          (Real.le_sqrt (by positivity) hκ_pos.le).mpr (by rw [sq]; exact_mod_cast Nat.sqrt_le κ)
        have h2 : (1 : ℝ) ≤ Real.sqrt κ :=
          (Real.le_sqrt (by norm_num) hκ_pos.le).mpr
            (by norm_num; exact_mod_cast (by omega : 1 ≤ κ))
        push_cast; linarith
      have hlogq_eq :
          Real.logb 2 ((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) = ((Nat.sqrt κ + 1 : ℕ) : ℝ) :=
        logb_two_pow (Nat.sqrt κ + 1)
      have hsamp_nat_lo : κ ^ 2 ≤ 2 * (κ + 1) * 2 ^ Nat.log 2 κ := by
        calc κ ^ 2 = κ * κ := sq κ
          _ ≤ (κ + 1) * 2 ^ (Nat.log 2 κ + 1) :=
            Nat.mul_le_mul (by omega) hlt_pow.le
          _ = 2 * (κ + 1) * 2 ^ Nat.log 2 κ := by rw [pow_succ]; ring
      have hsamp_nat_hi : 2 * (κ + 1) * 2 ^ Nat.log 2 κ ≤ κ ^ 3 := by
        have h2k : 2 * (κ + 1) ≤ κ * κ := by nlinarith
        calc 2 * (κ + 1) * 2 ^ Nat.log 2 κ ≤ (κ * κ) * κ :=
            Nat.mul_le_mul h2k hpow_le
          _ = κ ^ 3 := by ring
      have hsamp_lo :
          2 * Real.logb 2 (κ : ℝ) ≤
            Real.logb 2 ((2 * (κ + 1) * 2 ^ Nat.log 2 κ : ℕ) : ℝ) := by
        calc 2 * Real.logb 2 (κ : ℝ)
            = Real.logb 2 ((κ ^ 2 : ℕ) : ℝ) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hκ_pos]
                norm_num
          _ ≤ Real.logb 2 ((2 * (κ + 1) * 2 ^ Nat.log 2 κ : ℕ) : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity)
                  (by exact_mod_cast hsamp_nat_lo)
      have hsamp_hi :
          Real.logb 2 ((2 * (κ + 1) * 2 ^ Nat.log 2 κ : ℕ) : ℝ) ≤
            3 * Real.logb 2 (κ : ℝ) := by
        calc Real.logb 2 ((2 * (κ + 1) * 2 ^ Nat.log 2 κ : ℕ) : ℝ)
            ≤ Real.logb 2 ((κ ^ 3 : ℕ) : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity)
                  (by exact_mod_cast hsamp_nat_hi)
          _ = 3 * Real.logb 2 (κ : ℝ) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hκ_pos]
                norm_num
      simp only [standardProfile, Band.loMono, Band.hiMono, Mono.eval, hmax, cbdWidth_two,
        div_one, hlogq_eq]
      push_cast
      rw [Real.rpow_zero, Real.rpow_one, Real.rpow_zero]
      refine ⟨⟨by simpa using hdim_lo, by simpa using hdim_hi⟩,
        ⟨by simpa using hsqrt_lo, by simpa using hsqrt_hi⟩,
        ⟨by norm_num, by norm_num⟩,
        ⟨by simpa using hsqrt_lo, by simpa using hsqrt_hi⟩,
        ⟨by simpa using hsamp_lo, by simpa using hsamp_hi⟩,
        by exact_mod_cast (by omega : 1 ≤ Nat.sqrt κ + 1)⟩
    exact ⟨hall.mono (fun _ h => h.1),
      hall.mono (fun _ h => h.2.1),
      hall.mono (fun _ h => h.2.2.1),
      hall.mono (fun _ h => h.2.2.2.1),
      hall.mono (fun _ h => h.2.2.2.2.1),
      hall.mono (fun _ h => h.2.2.2.2.2),
      trivial⟩

/-- Polynomial-modulus Ring-LWE profile (`N ≈ κ`, `q = 2^{2(⌊log₂ κ⌋ + 1)} ≈ κ^2`, `η = 2`,
`m = 2(κ + 1)`), satisfying `PolyModulus` (`logq.d = 0 ∧ logq.e ≤ 1`). -/
def polyModProfile : LatticeProfile :=
  { standardProfile with
    logq := { lo := 2, hi := 4, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
    logRatio := { lo := 2, hi := 4, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num } }

noncomputable def polyModRingRegime : RingLWERegime where
  logN := standardRingRegime.logN
  logN_pos := standardRingRegime.logN_pos
  m := standardRingRegime.m
  m_pos := standardRingRegime.m_pos
  q κ := 2 ^ (2 * (Nat.log 2 κ + 1))
  q_ge κ := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (2 * (Nat.log 2 κ + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  η := standardRingRegime.η
  η_pos := standardRingRegime.η_pos
  secretMode := .cbd
  profile := polyModProfile
  fits := by
    have hstd := standardRingRegime.fits
    have hq : polyModProfile.logq.InBand
          (fun κ => Real.logb 2 ((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ)) ∧
        polyModProfile.logRatio.InBand
          (fun κ => Real.logb 2 (((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) / cbdWidth 2)) ∧
        ∀ᶠ κ : ℕ in atTop,
          1 ≤ Real.logb 2 (((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) / cbdWidth 2) := by
      have hall : ∀ᶠ κ : ℕ in atTop,
          (polyModProfile.logq.loMono.eval κ ≤
              Real.logb 2 ((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) ∧
            Real.logb 2 ((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) ≤
              polyModProfile.logq.hiMono.eval κ) ∧
          (polyModProfile.logRatio.loMono.eval κ ≤
              Real.logb 2 (((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) / cbdWidth 2) ∧
            Real.logb 2 (((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) / cbdWidth 2) ≤
              polyModProfile.logRatio.hiMono.eval κ) ∧
          1 ≤ Real.logb 2 (((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) / cbdWidth 2) := by
        filter_upwards [eventually_ge_atTop 4] with κ hκ
        have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
        have hpow_le : 2 ^ Nat.log 2 κ ≤ κ := Nat.pow_log_le_self 2 (by omega)
        have hlt_pow : κ < 2 ^ (Nat.log 2 κ + 1) := Nat.lt_pow_succ_log_self (by decide) κ
        have h1 : (1 : ℝ) ≤ Real.logb 2 (κ : ℝ) := by
          have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
            (show ((2 ^ 1 : ℕ) : ℝ) ≤ (κ : ℝ) by exact_mod_cast (by omega : 2 ≤ κ))
          rwa [logb_two_pow, Nat.cast_one] at this
        have hlog_le_succ : Real.logb 2 (κ : ℝ) ≤ ((Nat.log 2 κ + 1 : ℕ) : ℝ) := by
          have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hκ_pos
            (show (κ : ℝ) ≤ ((2 ^ (Nat.log 2 κ + 1) : ℕ) : ℝ) by exact_mod_cast hlt_pow.le)
          rwa [logb_two_pow] at this
        have hnatlog_le : ((Nat.log 2 κ : ℕ) : ℝ) ≤ Real.logb 2 (κ : ℝ) := by
          have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
            (show ((2 ^ Nat.log 2 κ : ℕ) : ℝ) ≤ (κ : ℝ) by exact_mod_cast hpow_le)
          rwa [logb_two_pow] at this
        have hlogq_eq :
            Real.logb 2 ((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) =
              ((2 * (Nat.log 2 κ + 1) : ℕ) : ℝ) :=
          logb_two_pow (2 * (Nat.log 2 κ + 1))
        simp only [polyModProfile, Band.loMono, Band.hiMono, Mono.eval, cbdWidth_two,
          div_one, hlogq_eq]
        push_cast at hlog_le_succ ⊢
        rw [Real.rpow_zero, Real.rpow_one]
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
      exact ⟨hall.mono (fun _ h => h.1), hall.mono (fun _ h => h.2.1),
        hall.mono (fun _ h => h.2.2)⟩
    exact ⟨hstd.1, hq.1, hstd.2.2.1, hq.2.1, hstd.2.2.2.2.1, hq.2.2, trivial⟩

/-- Polynomial-sample Arora–Ge regime (`samples ∈ [κ^6, κ^8]` with constant noise `η = 2`). -/
def aroraGeProfile : LatticeProfile :=
  { standardProfile with
    logSamples := { lo := 6, hi := 8, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num } }

/-- Realizable constant-modulus (`q = 8`, `η = 2`, `cbdWidth 2 = 1`, `log₂(q/σ) = 3`) BKW regime
with `2^{Θ(κ / log₂ κ)}` samples. -/
def bkwProfile : LatticeProfile where
  dim := { lo := 1 / 2, hi := 1, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logq := Band.exact 3 0 0 (by norm_num)
  eta := Band.exact 2 0 0 (by norm_num)
  logRatio := Band.exact 3 0 0 (by norm_num)
  logSamples := { lo := 16, hi := 20, d := 1, e := -1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  dim_growing := Or.inl (by norm_num)

/-- Under-sampled profile (`m = 2` scalar samples with `dim ≈ κ^2`): neither BKZ nor Arora–Ge nor
BKW applies. -/
def twoSampleSubexpProfile : LatticeProfile where
  dim := { lo := 1, hi := 2, d := 2, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logq := { lo := 1, hi := 2, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  eta := Band.exact 2 0 0 (by norm_num)
  logRatio := { lo := 1, hi := 2, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logSamples := Band.exact 1 0 0 (by norm_num)
  dim_growing := Or.inl (by norm_num)

/-- Degenerate `q = 2, η = 1` profile (`CBD(1) mod 2` is uniform on `ℤ_2`): every heuristic
returns `none`. -/
def tinyModulusWrapProfile : LatticeProfile where
  dim := { lo := 1, hi := 1, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logq := Band.exact 1 0 0 (by norm_num)
  eta := Band.exact 1 0 0 (by norm_num)
  logRatio := Band.exact (3 / 2) 0 0 (by norm_num)
  logSamples := { lo := 4, hi := 5, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  dim_growing := Or.inl (by norm_num)

/-- Large-modulus (`log₂ q ≈ κ^{20}`) Arora–Ge profile: cost accounts for mod-`q` bit-length
(`c = 95`, covering `O(M^3 (log₂ q)^4)` and `inputBits ≈ κ^{29}`). -/
def hugeModulusAroraProfile : LatticeProfile :=
  { aroraGeProfile with
    logq := { lo := 1, hi := 2, d := 20, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
    logRatio := { lo := 1, hi := 2, d := 20, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num } }

/-- Composite-factorial constant-modulus counterexample (`η = 2`, `q = 5! = 120`, `log₂ q ≈ 6.9`):
Arora–Ge polynomial vanishes identically mod `120`, so `aroraGeCost` must return `none`. -/
def compositeFactorialConstProfile : LatticeProfile where
  dim := { lo := 1, hi := 1, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logq := { lo := 13 / 2, hi := 7, d := 0, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  eta := Band.exact 2 0 0 (by norm_num)
  logRatio := { lo := 13 / 2, hi := 7, d := 0, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logSamples := { lo := 6, hi := 8, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  dim_growing := Or.inl (by norm_num)

/-- Polynomial-modulus Regev LWE profile (`n = κ`, `q ≈ κ^2`, `η = 2`, `log₂ q = log₂(q/σ) = 2 log₂ κ`):
under GSA, `log₂ β` cancels one `log₂ κ`, yielding true exponential BKZ cost `Θ(κ)` (`d = 1, e = 0`). -/
def polyModulusRegevProfile : LatticeProfile where
  dim := { lo := 1, hi := 1, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logq := Band.exact 2 0 1 (by norm_num)
  eta := Band.exact 2 0 0 (by norm_num)
  logRatio := Band.exact 2 0 1 (by norm_num)
  logSamples := { lo := 2, hi := 3, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  dim_growing := Or.inl (by norm_num)

/-- Overstretched-modulus Ring-LWE profile (`N ≈ κ`, `log₂ q ≈ κ^2`, `η = 2`, `m = 2(κ + 1)`):
`d₀ = 1 + 2 - 4 = -1 < 0`, so LLL breaks both decision and search Ring-LWE in polynomial time
(`d = 0, e = 1`), strictly below `secretGuessCost` (`4 · κ`). -/
def overstretchedProfile : LatticeProfile :=
  { standardProfile with
    logq := { lo := 1, hi := 2, d := 2, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
    logRatio := { lo := 1, hi := 2, d := 2, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num } }

noncomputable def overstretchedRingRegime : RingLWERegime where
  logN := standardRingRegime.logN
  logN_pos := standardRingRegime.logN_pos
  m := standardRingRegime.m
  m_pos := standardRingRegime.m_pos
  q κ := 2 ^ (κ ^ 2 + 1)
  q_ge κ := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (κ ^ 2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  η := standardRingRegime.η
  η_pos := standardRingRegime.η_pos
  secretMode := .cbd
  profile := overstretchedProfile
  fits := by
    have hstd := standardRingRegime.fits
    have hq : overstretchedProfile.logq.InBand (fun κ => Real.logb 2 ((2 ^ (κ ^ 2 + 1) : ℕ) : ℝ)) ∧
        overstretchedProfile.logRatio.InBand
          (fun κ => Real.logb 2 (((2 ^ (κ ^ 2 + 1) : ℕ) : ℝ) / cbdWidth 2)) ∧
        ∀ᶠ κ : ℕ in atTop, 1 ≤ Real.logb 2 (((2 ^ (κ ^ 2 + 1) : ℕ) : ℝ) / cbdWidth 2) := by
      have hall : ∀ᶠ κ : ℕ in atTop,
          (overstretchedProfile.logq.loMono.eval κ ≤ Real.logb 2 ((2 ^ (κ ^ 2 + 1) : ℕ) : ℝ) ∧
            Real.logb 2 ((2 ^ (κ ^ 2 + 1) : ℕ) : ℝ) ≤ overstretchedProfile.logq.hiMono.eval κ) ∧
          (overstretchedProfile.logRatio.loMono.eval κ ≤
              Real.logb 2 (((2 ^ (κ ^ 2 + 1) : ℕ) : ℝ) / cbdWidth 2) ∧
            Real.logb 2 (((2 ^ (κ ^ 2 + 1) : ℕ) : ℝ) / cbdWidth 2) ≤
              overstretchedProfile.logRatio.hiMono.eval κ) ∧
          1 ≤ Real.logb 2 (((2 ^ (κ ^ 2 + 1) : ℕ) : ℝ) / cbdWidth 2) := by
        filter_upwards [eventually_ge_atTop 2] with κ hκ
        have hlogq_eq :
            Real.logb 2 ((2 ^ (κ ^ 2 + 1) : ℕ) : ℝ) = ((κ ^ 2 + 1 : ℕ) : ℝ) :=
          logb_two_pow (κ ^ 2 + 1)
        have hlo : (1 : ℝ) * (κ : ℝ) ^ (2 : ℝ) ≤ ((κ ^ 2 + 1 : ℕ) : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact_mod_cast (by omega : 1 * κ ^ 2 ≤ κ ^ 2 + 1)
        have hhi : ((κ ^ 2 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * (κ : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have : κ ^ 2 + 1 ≤ 2 * κ ^ 2 := by nlinarith
          exact_mod_cast this
        simp only [overstretchedProfile, Band.loMono, Band.hiMono, Mono.eval, cbdWidth_two,
          div_one, hlogq_eq]
        push_cast
        rw [Real.rpow_zero]
        refine ⟨⟨by simpa using hlo, by simpa using hhi⟩,
          ⟨by simpa using hlo, by simpa using hhi⟩,
          by exact_mod_cast (by omega : 1 ≤ κ ^ 2 + 1)⟩
      exact ⟨hall.mono (fun _ h => h.1), hall.mono (fun _ h => h.2.1),
        hall.mono (fun _ h => h.2.2)⟩
    exact ⟨hstd.1, hq.1, hstd.2.2.1, hq.2.1, hstd.2.2.2.2.1, hq.2.2, trivial⟩

/-- Sample-dominated BKZ regime (`N ≈ κ`, `η ≈ κ`, `log₂ q ≈ √κ`, `2^{Θ(κ^{3/4})}` samples):
input scanning `gIn` at `(3/4, 0)` dominates sieve work `(1/2, 1)` while neither Arora–Ge nor BKW
applies. -/
def sampleDominatedBkzProfile : LatticeProfile where
  dim := standardProfile.dim
  logq := standardProfile.logq
  eta := Band.exact 1 1 0 (by norm_num)
  logRatio := standardProfile.logRatio
  logSamples := { lo := 1, hi := 2, d := 3 / 4, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  dim_growing := standardProfile.dim_growing

/-- Sub-quadratic polynomial-modulus LWE profile (`n = κ`, `q ≈ κ^{1/50}`, `η = 2`,
`log₂ q = log₂(q/σ) = (1/50) log₂ κ`): at `logRatio = (0, 1)`, `d_opt < β` clamps at full-block SVP
(`d_emb = β`), yielding `(53/200) · κ` rather than inflating to `(53/2) · κ`. -/
def subQuadraticPolyModulusProfile : LatticeProfile where
  dim := { lo := 1, hi := 1, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logq := Band.exact (1 / 50) 0 1 (by norm_num)
  eta := Band.exact 2 0 0 (by norm_num)
  logRatio := Band.exact (1 / 50) 0 1 (by norm_num)
  logSamples := { lo := 2, hi := 3, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  dim_growing := Or.inl (by norm_num)

/-- Decaying-ratio wrap-around profile (`logRatio.d = 0, logRatio.e = -1, logRatio.lo = 3`):
`bkzClassicalCost` and `bkzQuantumCost` must reject (`none`) rather than treating it as an
overstretched modulus. -/
def decayingRatioWrapProfile : LatticeProfile where
  dim := { lo := 1, hi := 1, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logq := Band.exact 3 0 0 (by norm_num)
  eta := Band.exact 2 0 0 (by norm_num)
  logRatio := Band.exact 3 0 (-1) (by norm_num)
  logSamples := { lo := 2, hi := 3, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  dim_growing := Or.inl (by norm_num)

/-- Composite-factorial growing-noise counterexample (`η = κ`, `q | (2κ + 1)!`, `log₂ q ≈ 8 κ`):
Arora–Ge polynomial vanishes identically mod `q`, so `aroraGeCost` must return `none`. -/
def compositeFactorialGrowingProfile : LatticeProfile where
  dim := { lo := 1, hi := 1, d := 10, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logq := { lo := 8, hi := 9, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  eta := Band.exact 1 1 0 (by norm_num)
  logRatio := { lo := 8, hi := 9, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logSamples := { lo := 40, hi := 50, d := 1, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  dim_growing := Or.inl (by norm_num)

/-- Opaque regime parameter mirroring `GrowingBranchingProgram.positiveWidth` in `ExpLUT`. -/
opaque testOpaqueShift : ℕ

noncomputable def opaqueScaleProfile : LatticeProfile where
  dim := {
    lo := ((2 ^ testOpaqueShift : ℕ) : ℚ) / 2
    hi := ((2 ^ testOpaqueShift : ℕ) : ℚ)
    d := 1
    e := 0
    lo_pos := by positivity
    lo_le_hi := by
      have hpos : (0 : ℚ) < ((2 ^ testOpaqueShift : ℕ) : ℚ) := by positivity
      linarith
  }
  logq := standardProfile.logq
  eta := standardProfile.eta
  logRatio := standardProfile.logRatio
  logSamples := {
    lo := 2
    hi := ((testOpaqueShift + 3 : ℕ) : ℚ)
    d := 0
    e := 1
    lo_pos := by norm_num
    lo_le_hi := by exact_mod_cast (by omega : 2 ≤ testOpaqueShift + 3)
  }
  dim_growing := Or.inl (by norm_num)

noncomputable def opaqueScaleRegime : RingLWERegime where
  logN κ := testOpaqueShift + max 1 (Nat.log 2 κ)
  logN_pos _ := by have := le_max_left 1 (Nat.log 2 0); omega
  m κ := 2 * (κ + 1)
  m_pos _ := by omega
  q κ := 2 ^ (Nat.sqrt κ + 1)
  q_ge κ := standardRingRegime.q_ge κ
  η _ := 2
  η_pos _ := by decide
  secretMode := .cbd
  profile := opaqueScaleProfile
  fits := by
    have hall : ∀ᶠ κ : ℕ in atTop,
        (opaqueScaleProfile.dim.loMono.eval κ ≤
            ((2 ^ (testOpaqueShift + max 1 (Nat.log 2 κ)) : ℕ) : ℝ) ∧
          ((2 ^ (testOpaqueShift + max 1 (Nat.log 2 κ)) : ℕ) : ℝ) ≤
            opaqueScaleProfile.dim.hiMono.eval κ) ∧
        (opaqueScaleProfile.logq.loMono.eval κ ≤
            Real.logb 2 ((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) ∧
          Real.logb 2 ((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) ≤
            opaqueScaleProfile.logq.hiMono.eval κ) ∧
        (opaqueScaleProfile.eta.loMono.eval κ ≤ (2 : ℝ) ∧
          (2 : ℝ) ≤ opaqueScaleProfile.eta.hiMono.eval κ) ∧
        (opaqueScaleProfile.logRatio.loMono.eval κ ≤
            Real.logb 2 (((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) / cbdWidth 2) ∧
          Real.logb 2 (((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) / cbdWidth 2) ≤
            opaqueScaleProfile.logRatio.hiMono.eval κ) ∧
        (opaqueScaleProfile.logSamples.loMono.eval κ ≤
            Real.logb 2 ((2 * (κ + 1) * 2 ^ (testOpaqueShift + max 1 (Nat.log 2 κ)) : ℕ) : ℝ) ∧
          Real.logb 2 ((2 * (κ + 1) * 2 ^ (testOpaqueShift + max 1 (Nat.log 2 κ)) : ℕ) : ℝ) ≤
            opaqueScaleProfile.logSamples.hiMono.eval κ) ∧
        1 ≤ Real.logb 2 (((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) / cbdWidth 2) := by
      filter_upwards [eventually_ge_atTop 4] with κ hκ
      have hlog_ge1 : 1 ≤ Nat.log 2 κ := Nat.log_pos (by decide : 1 < 2) (by omega)
      have hmax : max 1 (Nat.log 2 κ) = Nat.log 2 κ := max_eq_right hlog_ge1
      have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
      have hpow_le : 2 ^ Nat.log 2 κ ≤ κ := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : κ < 2 ^ (Nat.log 2 κ + 1) := Nat.lt_pow_succ_log_self (by decide) κ
      have hW_nonneg : (0 : ℝ) ≤ ((2 ^ testOpaqueShift : ℕ) : ℝ) := by positivity
      have hdim_split :
          ((2 ^ (testOpaqueShift + Nat.log 2 κ) : ℕ) : ℝ) =
            ((2 ^ testOpaqueShift : ℕ) : ℝ) * ((2 ^ Nat.log 2 κ : ℕ) : ℝ) := by
        rw [pow_add, Nat.cast_mul]
      have hdim_lo :
          ((2 ^ testOpaqueShift : ℕ) : ℝ) / 2 * (κ : ℝ) ≤
            ((2 ^ (testOpaqueShift + Nat.log 2 κ) : ℕ) : ℝ) := by
        have hcast : (κ : ℝ) < ((2 ^ (Nat.log 2 κ + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_pow
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at hcast
        have hbase : (1 / 2 : ℝ) * (κ : ℝ) ≤ ((2 ^ Nat.log 2 κ : ℕ) : ℝ) := by linarith
        rw [hdim_split]
        nlinarith
      have hdim_hi :
          ((2 ^ (testOpaqueShift + Nat.log 2 κ) : ℕ) : ℝ) ≤
            ((2 ^ testOpaqueShift : ℕ) : ℝ) * (κ : ℝ) := by
        have hbase : ((2 ^ Nat.log 2 κ : ℕ) : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hpow_le
        rw [hdim_split]
        exact mul_le_mul_of_nonneg_left hbase hW_nonneg
      have hsqrt_lo : (κ : ℝ) ^ (1 / 2 : ℝ) ≤ ((Nat.sqrt κ + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have hlt : (κ : ℝ) ≤ ((Nat.sqrt κ + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast (Nat.lt_succ_sqrt κ).le
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hlt⟩
      have hsqrt_hi : ((Nat.sqrt κ + 1 : ℕ) : ℝ) ≤ 2 * (κ : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have h1 : ((Nat.sqrt κ : ℕ) : ℝ) ≤ Real.sqrt κ :=
          (Real.le_sqrt (by positivity) hκ_pos.le).mpr (by rw [sq]; exact_mod_cast Nat.sqrt_le κ)
        have h2 : (1 : ℝ) ≤ Real.sqrt κ :=
          (Real.le_sqrt (by norm_num) hκ_pos.le).mpr
            (by norm_num; exact_mod_cast (by omega : 1 ≤ κ))
        push_cast; linarith
      have hlogq_eq :
          Real.logb 2 ((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) = ((Nat.sqrt κ + 1 : ℕ) : ℝ) :=
        logb_two_pow (Nat.sqrt κ + 1)
      have hsamp_nat_lo : κ ^ 2 ≤ 2 * (κ + 1) * 2 ^ (testOpaqueShift + Nat.log 2 κ) := by
        have hbase : κ ^ 2 ≤ 2 * (κ + 1) * 2 ^ Nat.log 2 κ := by
          calc κ ^ 2 = κ * κ := sq κ
            _ ≤ (κ + 1) * 2 ^ (Nat.log 2 κ + 1) := Nat.mul_le_mul (by omega) hlt_pow.le
            _ = 2 * (κ + 1) * 2 ^ Nat.log 2 κ := by rw [pow_succ]; ring
        exact le_trans hbase (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      have hsamp_nat_hi :
          2 * (κ + 1) * 2 ^ (testOpaqueShift + Nat.log 2 κ) ≤ 2 ^ testOpaqueShift * κ ^ 3 := by
        have h2k : 2 * (κ + 1) ≤ κ * κ := by nlinarith
        calc 2 * (κ + 1) * 2 ^ (testOpaqueShift + Nat.log 2 κ)
            = 2 ^ testOpaqueShift * (2 * (κ + 1) * 2 ^ Nat.log 2 κ) := by rw [pow_add]; ring
          _ ≤ 2 ^ testOpaqueShift * ((κ * κ) * κ) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul h2k hpow_le)
          _ = 2 ^ testOpaqueShift * κ ^ 3 := by ring
      have hsamp_lo :
          2 * Real.logb 2 (κ : ℝ) ≤
            Real.logb 2 ((2 * (κ + 1) * 2 ^ (testOpaqueShift + Nat.log 2 κ) : ℕ) : ℝ) := by
        calc 2 * Real.logb 2 (κ : ℝ)
            = Real.logb 2 ((κ ^ 2 : ℕ) : ℝ) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hκ_pos]
                norm_num
          _ ≤ Real.logb 2 ((2 * (κ + 1) * 2 ^ (testOpaqueShift + Nat.log 2 κ) : ℕ) : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity)
                  (by exact_mod_cast hsamp_nat_lo)
      have hsamp_hi :
          Real.logb 2 ((2 * (κ + 1) * 2 ^ (testOpaqueShift + Nat.log 2 κ) : ℕ) : ℝ) ≤
            ((testOpaqueShift + 3 : ℕ) : ℝ) * Real.logb 2 (κ : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.logb 2 (κ : ℝ) := by
          have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
            (show ((2 ^ 1 : ℕ) : ℝ) ≤ (κ : ℝ) by exact_mod_cast (by omega : 2 ≤ κ))
          rwa [logb_two_pow, Nat.cast_one] at this
        have hw : (testOpaqueShift : ℝ) ≤ (testOpaqueShift : ℝ) * Real.logb 2 (κ : ℝ) :=
          le_mul_of_one_le_right (by positivity) h1
        have hmul_log :
            Real.logb 2 ((2 ^ testOpaqueShift * κ ^ 3 : ℕ) : ℝ) =
              (testOpaqueShift : ℝ) + 3 * Real.logb 2 (κ : ℝ) := by
          rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity), logb_two_pow,
            Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hκ_pos]
          norm_num
        calc Real.logb 2 ((2 * (κ + 1) * 2 ^ (testOpaqueShift + Nat.log 2 κ) : ℕ) : ℝ)
            ≤ Real.logb 2 ((2 ^ testOpaqueShift * κ ^ 3 : ℕ) : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity)
                  (by exact_mod_cast hsamp_nat_hi)
          _ = (testOpaqueShift : ℝ) + 3 * Real.logb 2 (κ : ℝ) := hmul_log
          _ ≤ ((testOpaqueShift + 3 : ℕ) : ℝ) * Real.logb 2 (κ : ℝ) := by
                push_cast; linarith
      simp only [opaqueScaleProfile, standardProfile, Band.loMono, Band.hiMono, Mono.eval, hmax,
        cbdWidth_two, div_one, hlogq_eq]
      push_cast
      rw [Real.rpow_zero, Real.rpow_one, Real.rpow_zero]
      refine ⟨⟨by simpa using hdim_lo, by simpa using hdim_hi⟩,
        ⟨by simpa using hsqrt_lo, by simpa using hsqrt_hi⟩,
        ⟨by norm_num, by norm_num⟩,
        ⟨by simpa using hsqrt_lo, by simpa using hsqrt_hi⟩,
        ⟨by simpa using hsamp_lo, by simpa using hsamp_hi⟩,
        by exact_mod_cast (by omega : 1 ≤ Nat.sqrt κ + 1)⟩
    exact ⟨hall.mono (fun _ h => h.1),
      hall.mono (fun _ h => h.2.1),
      hall.mono (fun _ h => h.2.2.1),
      hall.mono (fun _ h => h.2.2.2.1),
      hall.mono (fun _ h => h.2.2.2.2.1),
      hall.mono (fun _ h => h.2.2.2.2.2),
      trivial⟩

end AssumptionLedger.Tests
