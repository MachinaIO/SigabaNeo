import PE.ExpLUT.Practical.Source.ExactCap.Integer

/-! Raw signed arrays and the exact quantized spectral predicate at each profile cap. -/
namespace AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
open Cslib.Probability PreimageSampling SpectralSampler
open ConcreteSpectral FinitePE FixedPoint BlockSampler
open scoped ComplexConjugate ENNReal
set_option maxHeartbeats 1900000
set_option maxRecDepth 3800
variable {n m a k : ℕ} {p : Params}

def smallTest (T : Raw 16 126 21) := test smallW 340 T
def calendarTest (T : Raw 32768 265 30) := test calendarW 21000 T

theorem small_iff (T : Trap small) :
    smallTest (centered T) = true ↔ Admitted smallProfile T 340 := by
  have h := test_iff (P := smallProfile) incl_small rfl rfl 340 T
  norm_num only [Rat.cast_ofNat] at h
  exact h

theorem noisy_iff (T : Trap smallNoisy) :
    smallTest (centered T) = true ↔ Admitted noisyProfile T 340 := by
  have h := test_iff (P := noisyProfile) incl_small rfl rfl 340 T
  norm_num only [Rat.cast_ofNat] at h
  exact h

theorem calendar_iff (T : Trap calendar) :
    calendarTest (centered T) = true ↔ Admitted calendarProfile T 21000 := by
  have h := test_iff (P := calendarProfile) incl_calendar rfl rfl 21000 T
  norm_num only [Rat.cast_ofNat] at h
  exact h

theorem accepts_zero {w : Pair} (hw : incl w = primitive m)
    {P : Profile p} (hr : P.roots = quantizedRoots p m)
    (hf : bits P = 64) (s : ℚ) : test w s (centered (0 : Trap p)) = true :=
  (test_iff hw hr hf _ _).mpr (verify_sound hw hr hf _ _ (verify_centered_zero p w s))

#print axioms small_iff
#print axioms noisy_iff
#print axioms calendar_iff
#print axioms accepts_zero

end AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
