import PE.ExpLUT.Practical.Gadget.Density

/-! Pointwise gadget comparison, masses of every syndrome, and conditional
laws for the three prescribed profiles. All bounds are uniform in the input. -/
namespace AdvancedEncryption.ExpLUT.Practical.ConcreteTV
open Cslib.Probability PreimageSampling SpectralSampler FinitePE CenterError
open scoped ENNReal
noncomputable section

variable {p : Params} [NeZero p.q]

/-- The canonical CDT budget and exact conditional comparison together
fit into the single gadget allowance. -/
theorem canonical_ideal (I : Input p) (P : Profile p) {u : ℝ≥0∞}
    (hd : GadgetDensity I P u) (v : Compact.R p)
    (hc : CloseTo (sampleG P.ok (GPV.transcript P.gadget) v) (exactG P v)
      (ENNReal.ofReal (1/2^50))) :
    CloseTo (sampleG P.ok (GPV.transcript P.gadget) v)
      (idealG (gadgetBase (scheme I P)) (gadget_nonempty (scheme I P)) v)
      (ENNReal.ofReal ε) := by
  apply (hc.trans (exactG_tv I P hd v)).mono
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num [ε])]
  exact ENNReal.ofReal_le_ofReal (by norm_num [ε])

theorem reference_ideal (I : Input p) (P : Profile p) {u : ℝ≥0∞}
    (hd : GadgetDensity I P u) (v : Compact.R p)
    (hc : CloseTo (sampleG P.ok (GPV.reference P.gadget) v) (exactG P v)
      (ENNReal.ofReal (1/2^51))) :
    CloseTo (sampleG P.ok (GPV.reference P.gadget) v)
      (idealG (gadgetBase (scheme I P)) (gadget_nonempty (scheme I P)) v)
      (ENNReal.ofReal ε) := by
  apply (hc.trans (exactG_tv I P hd v)).mono
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num [ε])]
  exact ENNReal.ofReal_le_ofReal (by norm_num [ε])

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_density (I : Input small) :
    GadgetDensity I smallProfile (Gadget.uniformMass small) :=
  Gadget.density I _ small_gpv_width (by decide +kernel)

theorem small_syndrome_mass (I : Input small) (v : Compact.R small) :
    (gadgetBase (scheme I smallProfile)).toOuterMeasure (gFiber v) ∈ Set.Icc
      (densityLower * Gadget.uniformMass small) (densityUpper * Gadget.uniformMass small) :=
  syndrome_mass I _ (small_density I) v

theorem small_exact_tv (I : Input small) (v : Compact.R small) :
    CloseTo (exactG smallProfile v)
      (idealG (gadgetBase (scheme I smallProfile)) (gadget_nonempty (scheme I smallProfile)) v)
      (ENNReal.ofReal (3*ε/4)) :=
  exactG_tv I _ (small_density I) v

theorem small_canonical_ideal (I : Input small) (v : Compact.R small) :
    CloseTo (sampleG smallProfile.ok (GPV.transcript smallProfile.gadget) v)
      (idealG (gadgetBase (scheme I smallProfile)) (gadget_nonempty (scheme I smallProfile)) v)
      (ENNReal.ofReal ε) :=
  canonical_ideal I _ (small_density I) v (small_canonical v)

theorem small_reference_ideal (I : Input small) (v : Compact.R small) :
    CloseTo (sampleG smallProfile.ok (GPV.reference smallProfile.gadget) v)
      (idealG (gadgetBase (scheme I smallProfile)) (gadget_nonempty (scheme I smallProfile)) v)
      (ENNReal.ofReal ε) :=
  reference_ideal I _ (small_density I) v (small_center v)

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_density (I : Input smallNoisy) :
    GadgetDensity I noisyProfile (Gadget.uniformMass smallNoisy) :=
  Gadget.density I _ noisy_gpv_width (by decide +kernel)

theorem noisy_syndrome_mass (I : Input smallNoisy) (v : Compact.R smallNoisy) :
    (gadgetBase (scheme I noisyProfile)).toOuterMeasure (gFiber v) ∈ Set.Icc
      (densityLower * Gadget.uniformMass smallNoisy) (densityUpper * Gadget.uniformMass smallNoisy) :=
  syndrome_mass I _ (noisy_density I) v

theorem noisy_exact_tv (I : Input smallNoisy) (v : Compact.R smallNoisy) :
    CloseTo (exactG noisyProfile v)
      (idealG (gadgetBase (scheme I noisyProfile)) (gadget_nonempty (scheme I noisyProfile)) v)
      (ENNReal.ofReal (3*ε/4)) :=
  exactG_tv I _ (noisy_density I) v

theorem noisy_canonical_ideal (I : Input smallNoisy) (v : Compact.R smallNoisy) :
    CloseTo (sampleG noisyProfile.ok (GPV.transcript noisyProfile.gadget) v)
      (idealG (gadgetBase (scheme I noisyProfile)) (gadget_nonempty (scheme I noisyProfile)) v)
      (ENNReal.ofReal ε) :=
  canonical_ideal I _ (noisy_density I) v (noisy_canonical v)

theorem noisy_reference_ideal (I : Input smallNoisy) (v : Compact.R smallNoisy) :
    CloseTo (sampleG noisyProfile.ok (GPV.reference noisyProfile.gadget) v)
      (idealG (gadgetBase (scheme I noisyProfile)) (gadget_nonempty (scheme I noisyProfile)) v)
      (ENNReal.ofReal ε) :=
  reference_ideal I _ (noisy_density I) v (noisy_center v)

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_density (I : Input calendar) :
    GadgetDensity I calendarProfile (Gadget.uniformMass calendar) :=
  Gadget.density I _ calendar_gpv_width (by decide +kernel)

theorem calendar_syndrome_mass (I : Input calendar) (v : Compact.R calendar) :
    (gadgetBase (scheme I calendarProfile)).toOuterMeasure (gFiber v) ∈ Set.Icc
      (densityLower * Gadget.uniformMass calendar) (densityUpper * Gadget.uniformMass calendar) :=
  syndrome_mass I _ (calendar_density I) v

theorem calendar_exact_tv (I : Input calendar) (v : Compact.R calendar) :
    CloseTo (exactG calendarProfile v)
      (idealG (gadgetBase (scheme I calendarProfile)) (gadget_nonempty (scheme I calendarProfile)) v)
      (ENNReal.ofReal (3*ε/4)) :=
  exactG_tv I _ (calendar_density I) v

theorem calendar_canonical_ideal (I : Input calendar) (v : Compact.R calendar) :
    CloseTo (sampleG calendarProfile.ok (GPV.transcript calendarProfile.gadget) v)
      (idealG (gadgetBase (scheme I calendarProfile)) (gadget_nonempty (scheme I calendarProfile)) v)
      (ENNReal.ofReal ε) :=
  canonical_ideal I _ (calendar_density I) v (calendar_canonical v)

theorem calendar_reference_ideal (I : Input calendar) (v : Compact.R calendar) :
    CloseTo (sampleG calendarProfile.ok (GPV.reference calendarProfile.gadget) v)
      (idealG (gadgetBase (scheme I calendarProfile)) (gadget_nonempty (scheme I calendarProfile)) v)
      (ENNReal.ofReal ε) :=
  reference_ideal I _ (calendar_density I) v (calendar_center v)

end
end AdvancedEncryption.ExpLUT.Practical.ConcreteTV
