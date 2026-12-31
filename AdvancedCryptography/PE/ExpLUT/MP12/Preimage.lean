import PE.ExpLUT.MP12.Dims
import SigabaNeoStd.Lattices.Trapdoor.MP12.Dyadic.Defs

/-!
# Public reference distribution for ExpLUT keys

The real and simulated key samplers in `MP12.Gaussian` are compared to
this same coset Gaussian. Its parameters depend only on the public
dimensions, the public key and the program.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.MP12

open Cslib Cslib.Probability SigabaNeo.Lattices SigabaNeo.Lattices.Trapdoor.MP12
open Dim Bounds Samplers
open scoped Matrix ENNReal

set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

variable (S κ : ℕ)

def keyWidth : ℝ := Dyadic.width (level S κ)

theorem level_ge : 224 ≤ level S κ := by
  unfold level
  have := sixteen_le_unit S κ
  omega

theorem keyWidth_ge :
    (2:ℝ)^((level S κ)*(level S κ) + level S κ) ≤ keyWidth S κ := by
  have hl := level_ge S κ
  unfold keyWidth
  generalize level S κ = t at *
  have ht : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hw : (2:ℝ)^(t*t+t) * t ≤ (Dyadic.W t:ℝ) := by
    exact_mod_cast (show 2^(t*t+t)*t ≤ Dyadic.W t from
      (pmul le_rfl Nat.lt_two_pow_self.le).trans (by unfold Dyadic.W Dyadic.B; rw [show t*t+t+t=t*t+2*t by omega]))
  calc
    _ = (2:ℝ)^(t*t+t) * t * (1/t) := by field_simp
    _ ≤ Dyadic.width t := mul_le_mul hw (Dyadic.inv_le_sqrt (by omega)) (by positivity) (by positivity)

theorem keyWidth_pos : 0 < keyWidth S κ :=
  lt_of_lt_of_le (by norm_num) (Dyadic.width_ge _ (level_ge S κ))

def Short (X : TrapMatrix (dims S κ)) : Prop :=
  ∀ k i, cnorm (X k i) ≤ 2^shiftBits S κ

variable (mpk : MPKt (dims S κ) κ) (F : BP (Pos κ))

def publicKeyLaw : PMF (Keyt (dims S κ)) :=
  ringIdeal (keyMat (helperMap (dims S κ)) mpk F) (keyWidth S κ) (keyWidth_pos S κ)
    (keyTarget mpk)

end AdvancedCryptography.ExpLUT.MP12
end
