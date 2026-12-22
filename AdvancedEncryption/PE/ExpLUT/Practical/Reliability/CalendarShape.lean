import PE.ExpLUT.Practical.Reliability.CalendarScalar
import PE.ExpLUT.Practical.FastTransformChecks

/-! Table entry conditions for Setup, encryption, white noise and every admitted radix-two rounding center. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Shape
open IntegerTable SpectralSampler FastTransform FixedPoint

theorem trunc_size {x : ℝ} {n : ℕ} (hx : |x| < (n:ℝ)) : (trunc x).natAbs < n := by
  have hb := abs_lt.mp hx
  unfold trunc
  split
  · rename_i h
    have lo := Int.floor_nonneg.mpr h
    have hi : ⌊x⌋ < (n:ℤ) := Int.floor_lt.mpr (by simpa using hb.2)
    omega
  · rename_i h
    have lo := Int.floor_nonneg.mpr (by linarith : 0 ≤ -x)
    have hi : ⌊-x⌋ < (n:ℤ) := Int.floor_lt.mpr (by push_cast; linarith)
    omega

/-- The stronger range required by the CDT initializer follows from
the bound before the inverse division, including the smallest N = 16. -/
theorem center {n d : ℕ} {x : Fin n → ℂ} {i : Fin n} (hn : 16 ≤ n)
    (hx : ‖beforeDiv d x i‖ < 2^64) :
    (centerInt d x i).natAbs < 2^60*unit := by
  apply trunc_size
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^64), abs_div,abs_of_pos
    (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)]
  have h : |(beforeDiv d x i).re| < 2^64 := (Complex.abs_re_le_norm _).trans_lt hx
  have hl : (16:ℝ) ≤ n := by exact_mod_cast hn
  have he : |(beforeDiv d x i).re| / n < 2^60 :=
    (div_lt_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)
  unfold unit
  norm_num
  linarith

theorem raw_size {P : Profile p} {d : ℕ} {I : Input p}
    (hp : 16 ≤ p.n) (hc : FastTransform.Checked d I P) (x : Seeds P) (i : Coordinate p) :
    (rawCenters d I P x i).natAbs < 2^60*unit := by
  rw [hc.centers,centersQ]
  exact center hp ((hc.ranges.finish x i.1).2 i.2).2.1

theorem round_size {P : Profile p} (h : P.roundingStd = trapdoorStdDev)
    {z : ℤ} (hz : z.natAbs < 2^60*unit) :
    Lookup.Sized (roundParams P factors z) := by
  constructor
  · exact hz
  · dsimp only [roundParams]; rw [h]
    apply Nat.le_floor
    norm_num [unit,trapdoorStdDev]
  · dsimp only [roundParams]; rw [h]
    have hl : ⌊(trapdoorStdDev:ℝ)*unit⌋₊ ≤ 5*unit :=
      Nat.floor_le_of_le (by norm_num [unit,trapdoorStdDev])
    exact (Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hl) :
      ⌊(trapdoorStdDev:ℝ)*unit⌋₊/unit ≤ 5).trans_lt (by decide)

theorem white : Lookup.Sized (seedParams factors) := by
  constructor <;> decide +kernel

def noiseParams (s : ℚ) : Parameters := ⟨0,⌊s*unit⌋₊,factors⟩

theorem noise_size {s : ℚ} (hs : s = calendar.sigmaT ∨ s = calendar.sigmaChi) :
    Lookup.Sized (noiseParams s) := by
  rcases hs with rfl|rfl <;> constructor <;>
    norm_num [noiseParams,calendar,unit,trapdoorStdDev] <;> decide +kernel

theorem calendar_rounding (I : Input calendar) (ha : Source.Admitted calendarProfile I.T 21000)
    (x : Seeds calendarProfile) (i : Coordinate calendar) :
    Lookup.Sized (roundParams calendarProfile factors (rawCenters 14 I calendarProfile x i)) :=
  round_size rfl (raw_size (by decide) (calendar_checked I ha) x i)

#print axioms calendar_rounding
#print axioms noise_size
end Shape

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
