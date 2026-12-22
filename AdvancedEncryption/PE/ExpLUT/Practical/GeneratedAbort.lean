import PE.ExpLUT.Practical.WhiteGrid
import PE.ExpLUT.Practical.FiniteCore

/-! Abort bounds for the generated tables on the fixed-address column tape.
Arithmetic faults, norm cutoffs and decryption errors are separate events. -/
namespace AdvancedEncryption.ExpLUT.Practical.ConcreteTV
open Compact BlockSampler BlockSampler.IntegerTable PreimageSampling SpectralSampler FinitePE
open scoped ENNReal
noncomputable section

variable {p : Params}

/-- The generated factors discharge the only non-unit-step rate premise. -/
theorem generated_abort [NeZero p.q] (I : Input p) (P : Profile p)
    (h : Initialized P factors) (hf : ConcreteSpectral.Widths P)
    (hp : p = smallNoisy ∨ p = calendar) :
    output I P (generated P factors h) none ≤
      ENNReal.ofReal (if p.n = 16 then 1 / 2^210 else 1 / 2^198) :=
  generated_abort_of_grid I P factors h hf hp WhiteGrid.rejection

local instance : NeZero small.q := ⟨by decide +kernel⟩
local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩
local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem small_rates : Rates (generated smallProfile factors smallInitialized) (3/10) := by
  refine ⟨WhiteGrid.rejection, fun a => narrow_rate _ (smallInitialized.rounding a) ?_,
    fun v e d => narrow_rate _ (smallInitialized.gadget v e d) (smallSigma e).2⟩
  change ⌊(trapdoorStdDev : ℝ) * unit⌋₊ < 8 * unit
  norm_num [trapdoorStdDev, unit]

theorem small_column_abort (I : Input small) :
    (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      none ≤ ENNReal.ofReal (1 / 2^210) := by
  rw [FiniteSampler.column_law]
  apply (output_at_rate I _ _ (by norm_num : (0:ℝ) ≤ 3/10) small_rates).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [calls, Params.mB, small]

theorem noisy_column_abort (I : Input smallNoisy) :
    (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      none ≤ ENNReal.ofReal (1 / 2^210) := by
  rw [FiniteSampler.column_law]
  exact generated_abort I noisyProfile noisyInitialized ⟨rfl,rfl,rfl⟩ (Or.inl rfl)

theorem calendar_column_abort (I : Input calendar) :
    (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      none ≤ ENNReal.ofReal (1 / 2^198) := by
  rw [FiniteSampler.column_law]
  exact generated_abort I calendarProfile calendarInitialized ⟨rfl,rfl,rfl⟩ (Or.inr rfl)

/-- Probability of any table abort in the independent anchor columns
of KeyGen, for each extension value before the final norm check. -/
theorem anchors_abort (H : Fits p) (P : Profile p) (D : Tables p)
    (K : PK p) (T : Trap p) (F : BP p) (v : Key p) {δ : ℝ≥0∞}
    (h : let _ : NeZero p.q := ⟨H.hq.ne'⟩
         ∀ I : Input p, (FiniteSampler.column I P D).law none ≤ δ) :
    (anchors H P D K T F v).law none ≤ (p.W : ℝ≥0∞) * δ := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  rw [anchors_law]
  have hx := independent_none (fun i => output (target K T F v i) P D) (δ := δ)
    (fun i => by rw [← FiniteSampler.column_law]; exact h _)
  rwa [Fintype.card_fin] at hx

theorem small_anchors_abort (K : PK small) (T : Trap small) (F : BP small) (v : Key small) :
    (anchors small_fits smallProfile (generated smallProfile factors smallInitialized) K T F v).law none ≤
      ENNReal.ofReal (1 / 2^208) := by
  refine (anchors_abort _ _ _ K T F v small_column_abort).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [small]

theorem noisy_anchors_abort (K : PK smallNoisy) (T : Trap smallNoisy) (F : BP smallNoisy) (v : Key smallNoisy) :
    (anchors noisy_fits noisyProfile (generated noisyProfile factors noisyInitialized) K T F v).law none ≤
      ENNReal.ofReal (1 / 2^208) := by
  refine (anchors_abort _ _ _ K T F v noisy_column_abort).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [smallNoisy, small]

theorem calendar_anchors_abort (K : PK calendar) (T : Trap calendar) (F : BP calendar) (v : Key calendar) :
    (anchors calendar_fits calendarProfile (generated calendarProfile factors calendarInitialized) K T F v).law none ≤
      ENNReal.ofReal (1 / 2^190) := by
  refine (anchors_abort _ _ _ K T F v calendar_column_abort).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [calendar]

end
end AdvancedEncryption.ExpLUT.Practical.ConcreteTV
