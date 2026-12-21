import PE.ExpLUT.Practical.Marginal.Slope
import PE.ExpLUT.Practical.Marginal.Round
import PE.ExpLUT.Practical.Marginal.Reference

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

def whiteBound : ℝ := 707106781186537/10^15
def actualBound : ℝ := (slack*whiteBound + roundErr) + 1/2^96

theorem white_upper (k : Fin calendar.tau) :
    avg (sphereLaw (Seed calendar) grid_pos) (fun z =>
      probe (D+2*V) (slope k ⬝ᵥ realVec z)) ≤ ENNReal.ofReal (slack * whiteBound) := by
  refine white_test (by norm_num [whiteBound]) rfl (by linarith [D_large,V_range.1])
    (by simpa [Seed] using calendar_sizes.dim) (slope_le k) ?_
  unfold whiteBound D
  linarith only [slope_energy k,V_range.2,
    pow_le_pow_left₀ (by norm_num) B_range.1 2]

theorem first_ne : first ≠ second := by decide

theorem conditioned (I : Input calendar) (k : Fin calendar.tau)
    {z : Seed calendar → ℤ} (hz : z ∈ good (Seed calendar)) :
    avg ((rounding calendarProfile.roundingPos (decoded I calendarProfile z)).map projectCol)
      (statistic k first second D) ≤
      probe (D+2*V) (slope k ⬝ᵥ realVec z) + ENNReal.ofReal roundErr := by
  rw [avg_map]
  simp_rw [statistic_lift]
  have he := center_shift I k hz
  exact rounded_upper (by decide +kernel : 10^90 ≤ calendar.q)
    (by simp [first_ne] : ((.inr k,first) : Coordinate calendar) ≠ (.inr k,second))
    calendarProfile.roundingPos V_range.1 V_range.2 _ he.1
    (by simpa [Coordinate,Params.mB] using calendar_sizes.dim)
    B_pos D_large le_rfl he.2

/-- Average the conditional bound on good seeds and charge the full
complement once. The model test is nonnegative on the entire tape. -/
theorem actual_upper (I : Input calendar) (k : Fin calendar.tau) :
    avg (untruncated (scheme I calendarProfile)) (statistic k first second D) ≤
      ENNReal.ofReal actualBound := by
  rw [seed_eq I calendarProfile rfl,avg_bind]
  have hd : 0 < D := by linarith [D_large]
  let g (z : Seed calendar → ℤ) :=
    probe (D+2*V) (slope k ⬝ᵥ realVec z) + ENNReal.ofReal roundErr
  apply (avg_good _ (g := g) (E := good (Seed calendar)) ?_ (fun _ hz => conditioned I k hz)).trans
  · unfold g actualBound
    rw [avg_add,avg_const,ENNReal.ofReal_add (by norm_num [slack,whiteBound,roundErr]) (by norm_num),
      ENNReal.ofReal_add (by norm_num [slack,whiteBound]) (by norm_num [roundErr])]
    exact add_le_add (add_le_add (white_upper k) le_rfl)
      (seed_tail (by simpa [Seed] using calendar_sizes.dim))
  · intro z
    exact (avg_mono _ fun _ => probe_le hd _).trans_eq (avg_const _ _)

theorem reference_lower (I : Input calendar) (ha : Admitted calendarProfile I.T 21000)
    (k : Fin calendar.tau) :
    ENNReal.ofReal refBound ≤ avg (Convolution.reference calendarProfile.gadgetStd I.T)
      (statistic k first second D) := by
  refine ref_lower I calendarProfile (calendar_source_conditions I ha).2.1 ?_
    calendar_sizes.dim k first_ne D_large ?_
  · norm_num [variance,calendar]
  · have hg : calendarProfile.gadgetStd = (4096+1:ℚ)*trapdoorStdDev := rfl
    norm_num [variance,hg,D,B_eq,calendar,trapdoorStdDev]

end
end AdvancedEncryption.ExpLUT.Practical.Source.Marginal
