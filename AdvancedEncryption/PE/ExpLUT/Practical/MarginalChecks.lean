import PE.ExpLUT.Practical.Marginal.Actual

namespace AdvancedEncryption.ExpLUT.Practical.Source.Marginal
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {ι : Type} [Fintype ι] {p : Params}

open Strict
local instance : NeZero calendar.q := ⟨by decide +kernel⟩

/-- Separation of two expectations at the exact marginal PMFs.
The test uses the first bottom row and the two angular indices from Strict.Pair. -/
theorem calendar_gap (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    avg (untruncated (scheme I calendarProfile)) (statistic ⟨0,by decide⟩ first second D) +
      ENNReal.ofReal (507/10^17) <
    avg (Convolution.reference calendarProfile.gadgetStd I.T) (statistic ⟨0,by decide⟩ first second D) := by
  let k : Fin calendar.tau := ⟨0,by decide⟩
  refine lt_of_le_of_lt (add_le_add (actual_upper I k) le_rfl)
    (lt_of_lt_of_le ?_ (reference_lower I ha k))
  rw [← ENNReal.ofReal_add (by norm_num [actualBound,slack,whiteBound,roundErr]) (by norm_num),
    ENNReal.ofReal_lt_ofReal_iff (by norm_num [refBound])]
  norm_num [actualBound,slack,whiteBound,roundErr,refBound]

theorem calendar_not_close (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    ¬ CloseTo (untruncated (scheme I calendarProfile))
      (Convolution.reference calendarProfile.gadgetStd I.T) (ENNReal.ofReal (507/10^17)) := by
  intro h
  exact (calendar_gap I ha).not_ge (avg_close h.symm (fun x => probe_le (by linarith [D_large]) _))

/-- Positive-part form of total variation on the projected perturbation laws. -/
theorem calendar_tv (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    ENNReal.ofReal (507/10^17) <
      ∑' x, (untruncated (scheme I calendarProfile) x -
        Convolution.reference calendarProfile.gadgetStd I.T x) :=
  lt_of_not_ge (fun h => calendar_not_close I ha (closeTo_iff_tsum_tsub_le.mpr h))

/-- Zero trapdoor, arbitrary left row and target. No admission premise is required. -/
theorem calendar_zero (a : Left calendar) (u : Compact.R calendar) :
    ENNReal.ofReal (507/10^17) <
      ∑' x, (untruncated (scheme ⟨a,0,u⟩ calendarProfile) x -
        Convolution.reference calendarProfile.gadgetStd (0 : Trap calendar) x) :=
  calendar_tv ⟨a,0,u⟩ (admitted_zero calendarProfile 21000)

theorem calendar_zero_not_close (a : Left calendar) (u : Compact.R calendar) :
    ¬ CloseTo (untruncated (scheme ⟨a,0,u⟩ calendarProfile))
      (Convolution.reference calendarProfile.gadgetStd (0 : Trap calendar))
      (ENNReal.ofReal (1/2^48)) := by
  intro h
  exact (calendar_zero a u).not_ge ((closeTo_iff_tsum_tsub_le.mp h).trans
    (ENNReal.ofReal_le_ofReal (by norm_num)))

end
end AdvancedEncryption.ExpLUT.Practical.Source.Marginal
