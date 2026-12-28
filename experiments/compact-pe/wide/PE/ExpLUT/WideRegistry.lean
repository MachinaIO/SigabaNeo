import PE.ExpLUT.WideNoise
import PE.ExpLUT.Regime.WideBridge

/-!
# Matching the compact instance at both endpoints

Select binary gadget row h*i for digit i. The decoder also projects the plain
coordinates to the shorter B and helper rows. The equalities are joint laws
of all retained coordinates of one instance.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Wide

open SigabaNeo.Lattices Dim

variable (S κ : ℕ)

theorem width_pos : 0 < widthBits S κ := by have := width_bits_lb S κ; omega

theorem width_fit : widthBits S κ * (scheme S κ).τ ≤ (dims S κ).K :=
  (bit_factorization S κ).ge

def readInstance : List Bool → CircInst (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) :=
  Bridge.Wide.decodeInst (dims S κ) (scheme S κ) (widthBits S κ) (width_pos S κ)
    (width_fit S κ)

theorem instance_real :
    (CircularRingLWE.realLaw (Bridge.circP (dims S κ))).map (readInstance S κ) =
      circReal (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (helpers S κ)
        (Samplers.χs S κ) (Samplers.χe S κ) := by
  refine Bridge.Wide.realLaw_decodeInst (dims S κ) (scheme S κ) (widthBits S κ)
    (width_pos S κ) (width_fit S κ) (helpers S κ) ?_ ?_
  · exact same_generator S κ
  · intro j s; rfl

theorem instance_ideal :
    (CircularRingLWE.idealLaw (Bridge.circP (dims S κ))).map (readInstance S κ) =
      circUnif (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) :=
  Bridge.Wide.idealLaw_decodeInst (dims S κ) (scheme S κ) (widthBits S κ) (width_pos S κ)
    (width_fit S κ)

end AdvancedCryptography.ExpLUT.Wide
