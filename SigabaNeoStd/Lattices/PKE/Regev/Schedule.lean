import SigabaNeoStd.Lattices.PKE.BitPKE
import SigabaNeoStd.Lattices.Schedules

/-!
# The decision-LWE schedule of the one-bit Regev submission

Packages `BitPKE.parameters` (`dim κ = (κ + 1)^3`, `q κ = 2 ^ width κ`, `noise κ = κ + 1`,
`rows κ = (dim κ + 1) * width κ + κ + 8`, uniform secrets) as a frozen `LWESchedule` with
`schedule.params κ = BitPKE.parameters κ`.
-/

namespace SigabaNeo.Lattices.PKE.Regev.Schedule

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices SigabaNeo.Lattices.Schedules Filter
open BitPKE (dim width noise rows parameters)

/-- Asymptotic profile of `BitPKE.parameters`:
* `dim ∈ [1, 2] · κ^3`;
* `log₂ q = width ∈ [6, 10] · log₂ κ`;
* `η = noise ∈ [1, 2] · κ`;
* `log₂(q / √(η / 2)) ∈ [5, 10] · log₂ κ`;
* `log₂(rows) ∈ [3, 5] · log₂ κ` and `rows ∈ [6, 24] · κ^3 log₂ κ`. -/
def profile : LatticeProfile where
  dim := { lo := 1, hi := 2, d := 3, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logq := { lo := 6, hi := 10, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  eta := { lo := 1, hi := 2, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logRatio := { lo := 5, hi := 10, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logSamples := { lo := 3, hi := 5, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  samples := some { lo := 6, hi := 24, d := 3, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  dim_growing := Or.inl (by norm_num)

private theorem logb_two_pow (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num)]

noncomputable def schedule : LWESchedule where
  n := dim
  n_pos κ := Nat.one_le_pow 3 (κ + 1) (by omega)
  m := rows
  m_ge κ := by unfold rows; omega
  q κ := 2 ^ width κ
  q_ge κ := by
    have hw : 1 ≤ width κ := by unfold width; omega
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ width κ := Nat.pow_le_pow_right (by decide) hw
  η := noise
  η_pos κ := by unfold noise; omega
  secretMode := .uniform
  profile := profile
  fits := by
    have hall : ∀ᶠ κ : ℕ in atTop,
        (profile.dim.loMono.eval κ ≤ (dim κ : ℝ) ∧ (dim κ : ℝ) ≤ profile.dim.hiMono.eval κ) ∧
        (profile.logq.loMono.eval κ ≤ Real.logb 2 ((2 ^ width κ : ℕ) : ℝ) ∧
          Real.logb 2 ((2 ^ width κ : ℕ) : ℝ) ≤ profile.logq.hiMono.eval κ) ∧
        (profile.eta.loMono.eval κ ≤ (noise κ : ℝ) ∧ (noise κ : ℝ) ≤ profile.eta.hiMono.eval κ) ∧
        (profile.logRatio.loMono.eval κ ≤
            Real.logb 2 (((2 ^ width κ : ℕ) : ℝ) / cbdWidth (noise κ)) ∧
          Real.logb 2 (((2 ^ width κ : ℕ) : ℝ) / cbdWidth (noise κ)) ≤
            profile.logRatio.hiMono.eval κ) ∧
        (profile.logSamples.loMono.eval κ ≤ Real.logb 2 (rows κ : ℝ) ∧
          Real.logb 2 (rows κ : ℝ) ≤ profile.logSamples.hiMono.eval κ) ∧
        1 ≤ Real.logb 2 (((2 ^ width κ : ℕ) : ℝ) / cbdWidth (noise κ)) ∧
        ((6 : ℝ) * (κ : ℝ) ^ (3 : ℝ) * Real.logb 2 (κ : ℝ) ≤ (rows κ : ℝ) ∧
          (rows κ : ℝ) ≤ (24 : ℝ) * (κ : ℝ) ^ (3 : ℝ) * Real.logb 2 (κ : ℝ)) := by
      filter_upwards [eventually_ge_atTop 256] with κ hκ
      have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
      have hlog_ge8 : (8 : ℝ) ≤ Real.logb 2 (κ : ℝ) := by
        have h256 : ((2 ^ 8 : ℕ) : ℝ) ≤ (κ : ℝ) := by exact_mod_cast (by omega : 2 ^ 8 ≤ κ)
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h256
        rwa [logb_two_pow] at this
      have hpow_le : 2 ^ Nat.log 2 κ ≤ κ := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : κ < 2 ^ (Nat.log 2 κ + 1) := Nat.lt_pow_succ_log_self (by decide) κ
      have hsize_lo : Nat.log 2 κ + 1 ≤ Nat.size (κ + 1) := by
        by_contra hlt
        have hle : Nat.size (κ + 1) ≤ Nat.log 2 κ := by omega
        have := Nat.size_le.mp hle
        omega
      have hsize_hi : Nat.size (κ + 1) ≤ Nat.log 2 κ + 2 := by
        rw [Nat.size_le, pow_succ]
        omega
      have hlog_le_succ : Real.logb 2 (κ : ℝ) ≤ ((Nat.log 2 κ + 1 : ℕ) : ℝ) := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hκ_pos
          (show (κ : ℝ) ≤ ((2 ^ (Nat.log 2 κ + 1) : ℕ) : ℝ) by exact_mod_cast hlt_pow.le)
        rwa [logb_two_pow] at this
      have hnatlog_le : ((Nat.log 2 κ : ℕ) : ℝ) ≤ Real.logb 2 (κ : ℝ) := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
          (show ((2 ^ Nat.log 2 κ : ℕ) : ℝ) ≤ (κ : ℝ) by exact_mod_cast hpow_le)
        rwa [logb_two_pow] at this
      have hw_lo : 6 * Real.logb 2 (κ : ℝ) ≤ (width κ : ℝ) := by
        have hs : ((Nat.log 2 κ + 1 : ℕ) : ℝ) ≤ (Nat.size (κ + 1) : ℝ) := by
          exact_mod_cast hsize_lo
        unfold width
        push_cast
        linarith
      have hw_hi : (width κ : ℝ) ≤ 10 * Real.logb 2 (κ : ℝ) := by
        have hs : (Nat.size (κ + 1) : ℝ) ≤ ((Nat.log 2 κ + 2 : ℕ) : ℝ) := by
          exact_mod_cast hsize_hi
        unfold width
        push_cast at hs ⊢
        linarith
      have hdim_nat_lo : κ ^ 3 ≤ dim κ := by
        unfold dim
        exact Nat.pow_le_pow_left (by omega) 3
      have hdim_nat_succ_hi : dim κ + 1 ≤ 2 * κ ^ 3 := by
        unfold dim
        have htail : 3 * κ ^ 2 + 3 * κ + 2 ≤ κ * κ ^ 2 := by nlinarith
        calc (κ + 1) ^ 3 + 1 = κ ^ 3 + (3 * κ ^ 2 + 3 * κ + 2) := by ring
          _ ≤ κ ^ 3 + κ * κ ^ 2 := Nat.add_le_add_left htail _
          _ = 2 * κ ^ 3 := by ring
      have hdim_nat_hi : dim κ ≤ 2 * κ ^ 3 := by omega
      have hk1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast (by omega : 1 ≤ κ)
      have hcbd_ge1 : (1 : ℝ) ≤ cbdWidth (noise κ) := by
        unfold cbdWidth noise
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        push_cast; linarith
      have hcbd_le_k : cbdWidth (noise κ) ≤ (κ : ℝ) := by
        unfold cbdWidth noise
        refine Real.sqrt_le_iff.mpr ⟨hκ_pos.le, ?_⟩
        push_cast; nlinarith
      have hcbd_pos : (0 : ℝ) < cbdWidth (noise κ) := lt_of_lt_of_le zero_lt_one hcbd_ge1
      have hq_pos : (0 : ℝ) < ((2 ^ width κ : ℕ) : ℝ) := by positivity
      have hrat_lo :
          5 * Real.logb 2 (κ : ℝ) ≤
            Real.logb 2 (((2 ^ width κ : ℕ) : ℝ) / cbdWidth (noise κ)) := by
        have hdiv : ((2 ^ width κ : ℕ) : ℝ) / (κ : ℝ) ≤
            ((2 ^ width κ : ℕ) : ℝ) / cbdWidth (noise κ) :=
          div_le_div_of_nonneg_left hq_pos.le hcbd_pos hcbd_le_k
        calc 5 * Real.logb 2 (κ : ℝ)
            ≤ (width κ : ℝ) - Real.logb 2 (κ : ℝ) := by linarith
          _ = Real.logb 2 (((2 ^ width κ : ℕ) : ℝ) / (κ : ℝ)) := by
                rw [Real.logb_div hq_pos.ne' hκ_pos.ne', logb_two_pow]
          _ ≤ Real.logb 2 (((2 ^ width κ : ℕ) : ℝ) / cbdWidth (noise κ)) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv
      have hrat_hi :
          Real.logb 2 (((2 ^ width κ : ℕ) : ℝ) / cbdWidth (noise κ)) ≤
            10 * Real.logb 2 (κ : ℝ) := by
        have hdiv : ((2 ^ width κ : ℕ) : ℝ) / cbdWidth (noise κ) ≤ ((2 ^ width κ : ℕ) : ℝ) :=
          div_le_self hq_pos.le hcbd_ge1
        calc Real.logb 2 (((2 ^ width κ : ℕ) : ℝ) / cbdWidth (noise κ))
            ≤ Real.logb 2 ((2 ^ width κ : ℕ) : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv
          _ = (width κ : ℝ) := logb_two_pow (width κ)
          _ ≤ 10 * Real.logb 2 (κ : ℝ) := hw_hi
      have hrows_pos : (0 : ℝ) < (rows κ : ℝ) := by
        exact_mod_cast (by unfold rows; omega : 0 < rows κ)
      have hrows_nat_lo : κ ^ 3 ≤ rows κ := by
        have hw1 : 1 ≤ width κ := by unfold width; omega
        unfold rows
        nlinarith
      have hrows_nat_hi : rows κ ≤ κ ^ 5 := by
        have hlog_self : Nat.log 2 κ ≤ κ := Nat.log_le_self 2 κ
        have hw_k : width κ ≤ 7 * κ := by unfold width; omega
        have h1 : (dim κ + 1) * width κ ≤ 14 * κ ^ 4 := by
          calc (dim κ + 1) * width κ ≤ (2 * κ ^ 3) * (7 * κ) :=
                Nat.mul_le_mul hdim_nat_succ_hi hw_k
            _ = 14 * κ ^ 4 := by ring
        have h2 : κ + 8 ≤ κ ^ 4 := by
          have hk3 : 1 ≤ κ ^ 3 := Nat.one_le_pow 3 κ (by omega)
          calc κ + 8 ≤ 2 * κ := by omega
            _ ≤ κ * κ := by nlinarith
            _ = (κ * κ) * 1 := by ring
            _ ≤ (κ * κ) * (κ * κ) := Nat.mul_le_mul_left _ (by nlinarith)
            _ = κ ^ 4 := by ring
        have h15 : 15 * κ ^ 4 ≤ κ ^ 5 := by
          calc 15 * κ ^ 4 ≤ κ * κ ^ 4 := Nat.mul_le_mul_right _ (by omega)
            _ = κ ^ 5 := by ring
        unfold rows
        omega
      have hlsamp_lo : 3 * Real.logb 2 (κ : ℝ) ≤ Real.logb 2 (rows κ : ℝ) := by
        calc 3 * Real.logb 2 (κ : ℝ)
            = Real.logb 2 ((κ ^ 3 : ℕ) : ℝ) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hκ_pos]
                norm_num
          _ ≤ Real.logb 2 (rows κ : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity)
                  (by exact_mod_cast hrows_nat_lo)
      have hlsamp_hi : Real.logb 2 (rows κ : ℝ) ≤ 5 * Real.logb 2 (κ : ℝ) := by
        calc Real.logb 2 (rows κ : ℝ)
            ≤ Real.logb 2 ((κ ^ 5 : ℕ) : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) hrows_pos
                  (by exact_mod_cast hrows_nat_hi)
          _ = 5 * Real.logb 2 (κ : ℝ) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hκ_pos]
                norm_num
      have h3 : (κ : ℝ) ^ (3 : ℝ) = ((κ ^ 3 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]; norm_num
      have hsamp_dir_lo :
          (6 : ℝ) * (κ : ℝ) ^ (3 : ℝ) * Real.logb 2 (κ : ℝ) ≤ (rows κ : ℝ) := by
        have hd1 : ((κ ^ 3 : ℕ) : ℝ) ≤ ((dim κ + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : κ ^ 3 ≤ dim κ + 1)
        have hmul : ((κ ^ 3 : ℕ) : ℝ) * (6 * Real.logb 2 (κ : ℝ)) ≤
            ((dim κ + 1 : ℕ) : ℝ) * (width κ : ℝ) :=
          mul_le_mul hd1 hw_lo (by linarith) (by positivity)
        have hbase : ((dim κ + 1 : ℕ) : ℝ) * (width κ : ℝ) ≤ (rows κ : ℝ) := by
          unfold rows; push_cast; linarith
        rw [h3]; nlinarith
      have hsamp_dir_hi :
          (rows κ : ℝ) ≤ (24 : ℝ) * (κ : ℝ) ^ (3 : ℝ) * Real.logb 2 (κ : ℝ) := by
        have hd2 : ((dim κ + 1 : ℕ) : ℝ) ≤ 2 * ((κ ^ 3 : ℕ) : ℝ) := by
          exact_mod_cast hdim_nat_succ_hi
        have hmul : ((dim κ + 1 : ℕ) : ℝ) * (width κ : ℝ) ≤
            (2 * ((κ ^ 3 : ℕ) : ℝ)) * (10 * Real.logb 2 (κ : ℝ)) :=
          mul_le_mul hd2 hw_hi (by positivity) (by positivity)
        have htail_nat : κ + 8 ≤ 4 * κ ^ 3 := by nlinarith
        have htail_real : ((κ + 8 : ℕ) : ℝ) ≤ 4 * ((κ ^ 3 : ℕ) : ℝ) * Real.logb 2 (κ : ℝ) := by
          have ht1 : ((κ + 8 : ℕ) : ℝ) ≤ 4 * ((κ ^ 3 : ℕ) : ℝ) := by exact_mod_cast htail_nat
          calc ((κ + 8 : ℕ) : ℝ) ≤ (4 * ((κ ^ 3 : ℕ) : ℝ)) * 1 := by linarith
            _ ≤ (4 * ((κ ^ 3 : ℕ) : ℝ)) * Real.logb 2 (κ : ℝ) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hrows_eq : (rows κ : ℝ) =
            ((dim κ + 1 : ℕ) : ℝ) * (width κ : ℝ) + ((κ + 8 : ℕ) : ℝ) := by
          unfold rows; push_cast; ring
        rw [h3, hrows_eq]; linarith
      have hdim_lo_r : (1 : ℝ) * (κ : ℝ) ^ (3 : ℝ) ≤ (dim κ : ℝ) := by
        rw [h3, one_mul]; exact_mod_cast hdim_nat_lo
      have hdim_hi_r : (dim κ : ℝ) ≤ (2 : ℝ) * (κ : ℝ) ^ (3 : ℝ) := by
        rw [h3]; exact_mod_cast hdim_nat_hi
      have heta_lo_r : (1 : ℝ) * (κ : ℝ) ≤ (noise κ : ℝ) := by
        unfold noise; push_cast; linarith
      have heta_hi_r : (noise κ : ℝ) ≤ (2 : ℝ) * (κ : ℝ) := by
        unfold noise; push_cast; linarith
      have hrat_ge1 : 1 ≤ Real.logb 2 (((2 ^ width κ : ℕ) : ℝ) / cbdWidth (noise κ)) := by
        linarith
      simp only [profile, Band.loMono, Band.hiMono, Mono.eval, logb_two_pow]
      push_cast
      rw [Real.rpow_zero, Real.rpow_one, Real.rpow_zero]
      refine ⟨⟨by simpa using hdim_lo_r, by simpa using hdim_hi_r⟩,
        ⟨by simpa using hw_lo, by simpa using hw_hi⟩,
        ⟨by simpa using heta_lo_r, by simpa using heta_hi_r⟩,
        ⟨by simpa using hrat_lo, by simpa using hrat_hi⟩,
        ⟨by simpa using hlsamp_lo, by simpa using hlsamp_hi⟩,
        by simpa using hrat_ge1,
        ⟨hsamp_dir_lo, hsamp_dir_hi⟩⟩
    exact ⟨hall.mono (fun _ h => h.1),
      hall.mono (fun _ h => h.2.1),
      hall.mono (fun _ h => h.2.2.1),
      hall.mono (fun _ h => h.2.2.2.1),
      hall.mono (fun _ h => h.2.2.2.2.1),
      hall.mono (fun _ h => h.2.2.2.2.2.1),
      hall.mono (fun κ h => by
        have h' := h.2.2.2.2.2.2
        simp only [Band.loMono, Band.hiMono, Mono.eval]
        push_cast
        rwa [Real.rpow_one])⟩

theorem params_eq (κ : ℕ) : schedule.params κ = parameters κ := rfl

noncomputable def dlwePremise : Premise BitPKE.registry :=
  BitPKE.premise.DLWE schedule size(κ) growth(2 ^ (32 * κ))

theorem premise_iff :
    dlwePremise.Holds ↔ Hard (fun κ ↦ (Lattices.LWE (parameters κ)).problem)
      growth(2 ^ (32 * κ)) := by
  change Hard (fun i ↦ (Lattices.LWE (schedule.params (Subst.identity.eval i))).problem)
    growth(2 ^ (32 * κ)) ↔ _
  simp [params_eq]

end SigabaNeo.Lattices.PKE.Regev.Schedule
