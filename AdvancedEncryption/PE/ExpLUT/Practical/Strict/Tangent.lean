import PE.ExpLUT.Practical.Strict.Series

namespace AdvancedEncryption.ExpLUT.Practical.Source.Strict
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m d : ℕ}
variable {s γ K L U e t h g b δ : ℝ}

/-- Two real coordinates in the bottom row of the calendar sampler. -/
def first : Fin calendar.n := ⟨2048,by decide⟩
def second : Fin calendar.n := ⟨10240,by decide⟩
def rate14 : ℝ := 869/10^20

theorem slope14 :
    ‖primitive 14 - exactRoot 14 + (rate14:ℂ)*Complex.I*exactRoot 14‖ ≤ 6/10^20 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  obtain ⟨⟨hr,l,h⟩,hi,u,v⟩ := step14
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,hr,hi,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,rate14,exactRoot]
  push_cast
  rw [abs_eq_max_neg,abs_eq_max_neg,max_def,max_def]
  split_ifs <;> linarith

def tangent (i : ℕ) (v : ℂ) := v-(i:ℂ)*(rate14:ℂ)*Complex.I*v

theorem power_tangent (i : ℕ) (hi : i ≤ 16384) :
    ‖power i (primitive 14) - tangent i (exactRoot 14 ^ i)‖ ≤ i*(29/10^20:ℝ) := by
  induction i with
  | zero => simp [power,tangent]
  | succ i ih =>
    let w := primitive 14
    let z := exactRoot 14
    let v := power i w
    have hz : ‖z‖ = 1 := unit_root _
    have hi' : (i:ℝ) ≤ 16384 := by exact_mod_cast (show i ≤ 16384 by omega)
    have hv : ‖v-z^i‖ ≤ i*(896/10^20:ℝ) :=
      power_bound sharper14 (by norm_num) (by linarith) (by norm_num [LDL.ulp])
    have he : power (i+1) w - tangent (i+1) (z^(i+1)) =
        (LDL.times 64 v w - v*w) + (v-tangent i (z^i))*z +
        ((v-z^i)*(w-z) + z^i*(w-z+(rate14:ℂ)*Complex.I*z)) := by
      rw [power,pow_succ]
      unfold tangent v
      push_cast;ring
    change ‖power (i+1) w - tangent (i+1) (z^(i+1))‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    rw [norm_mul,norm_mul,norm_mul,hz,norm_pow,hz,one_pow,mul_one,one_mul]
    have ha : ‖(v-z^i)‖ * ‖w-z‖ ≤ i*(896/10^20:ℝ)*(873/10^20) :=
      mul_le_mul hv sharper14 (norm_nonneg _) (by positivity)
    refine (add_le_add (add_le_add (times_err _ _ _) (ih (by omega)))
      (add_le_add ha slope14)).trans ?_
    unfold LDL.ulp; push_cast; linarith

def residualIndex (j i : Fin calendar.n) :=
  (2*j.val+1)*i.val % 65536 % 16384

theorem root_tangent (j i : Fin calendar.n) :
    ‖calendarProfile.roots j i - tangent (residualIndex j i) (idealRoots calendar 14 j i)‖ ≤
      16384*(29/10^20:ℝ) := by
  let m := residualIndex j i
  let a := Complex.I^(((2*j.val+1)*i.val % 65536) / 16384)
  have hm : m ≤ 16384 := (Nat.mod_lt _ (by norm_num : 0 < 16384)).le
  change ‖a * power m (primitive 14) - tangent m (a * exactRoot 14^m)‖ ≤ _
  rw [show tangent m (a*exactRoot 14^m) = a*tangent m (exactRoot 14^m) by unfold tangent;ring,
    ← mul_sub,norm_mul,show ‖a‖ = 1 by simp [a,norm_pow],one_mul]
  exact (power_tangent m hm).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by norm_num))

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict
