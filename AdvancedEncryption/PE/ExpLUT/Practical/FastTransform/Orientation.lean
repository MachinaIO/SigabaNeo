import PE.ExpLUT.Practical.FastTransform.Network
import PE.ExpLUT.Practical.Strict.Tangent

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
open Strict

def radial := (96/10^16 : ℝ)
def driftUnit := (77/10^15 : ℝ)
def offset : ℂ := 1 - (712/10^16:ℂ)*Complex.I
def orient := offset / (‖offset‖:ℂ)

theorem offset_sq : ‖offset‖^2 = 1 + (712/10^16:ℝ)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  norm_num [offset]

theorem orient_norm : ‖orient‖ = 1 := by
  have ht : 0 < ‖offset‖ := by nlinarith [offset_sq,norm_nonneg offset]
  rw [orient,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_self ht.ne']

theorem offset_dist : ‖offset-orient‖ ≤ (1/10^24:ℝ) := by
  have ht : 1 ≤ ‖offset‖ := by nlinarith [offset_sq,norm_nonneg offset]
  rw [show offset-orient=((‖offset‖:ℂ)-1)*orient by
    rw [sub_mul,one_mul,show (‖offset‖:ℂ)*orient = offset by
      unfold orient;rw [mul_div_cancel₀ _ (by exact_mod_cast (by linarith : ‖offset‖ ≠ 0))]],
    norm_mul,orient_norm,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  nlinarith [offset_sq,sq_nonneg (‖offset‖-1)]

theorem orient_gap : ‖1-orient‖ ≤ driftUnit := by
  have hb : ‖1-offset‖ ≤ (712/10^16:ℝ) := by
    rw [offset,sub_sub_cancel,norm_mul,Complex.norm_I,mul_one,norm_div];norm_num
  exact (norm_sub_le_norm_sub_add_norm_sub _ offset _).trans ((add_le_add hb offset_dist).trans
    (by norm_num [driftUnit]))

structure Aligned (n : ℕ) (r : RowData) (z c : ℂ) : Prop where
  unit : ‖c‖ = 1
  near : ‖1-c‖ ≤ driftUnit
  exactUnit : ‖z‖ = 1
  angle : ∀ i < n, ‖r i - c*z^i‖ ≤ driftUnit
  radius : ∀ i < n, |‖r i‖^2-1| ≤ radial

theorem Aligned.star {r : RowData} {z c : ℂ} (h : Aligned n r z c) :
    Aligned n (starRow r) (conj z) (conj c) := by
  refine ⟨by rw [Complex.norm_conj,h.unit],?_,by rw [Complex.norm_conj,h.exactUnit],fun i hi => ?_,
    fun i hi => by rw [starRow,Complex.norm_conj];exact h.radius i hi⟩
  · simpa only [map_sub,map_one] using (Complex.norm_conj (1-c)).le.trans h.near
  · rw [starRow,← map_pow,← map_mul,← map_sub,Complex.norm_conj];exact h.angle i hi

theorem power_aligned (i : ℕ) (hi : i < 16384) :
    ‖power i (primitive 14) - orient * exactRoot 14 ^ i‖ ≤ driftUnit ∧
      |‖power i (primitive 14)‖^2-1| ≤ radial := by
  let x := exactRoot 14 ^ i
  let a := (i:ℝ)*rate14
  let v : ℂ := 1 - (a:ℂ)*Complex.I
  have ha : 0 ≤ a := by unfold a rate14;positivity
  have hi' : (i:ℝ) ≤ 16384 := by exact_mod_cast hi.le
  have hu : a ≤ 1424/10^16 := by unfold a rate14;linarith
  have hx : ‖x‖ = 1 := by simp [x,norm_pow,unit_root]
  have he : ‖power i (primitive 14)-v*x‖ ≤ (476/10^17:ℝ) := by
    have hv : v*x = tangent i x := by unfold tangent v a;push_cast;ring
    rw [hv]; exact (power_tangent i hi.le).trans (by linarith)
  have hv : ‖v‖^2 = 1+a^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply];simp [v];ring
  have hw : ‖v*x‖ = ‖v‖ := by rw [norm_mul,hx,mul_one]
  constructor
  · have h₀ : ‖v-offset‖ ≤ 712/10^16 := by
      rw [show v-offset=(((712/10^16:ℝ)-a:ℝ):ℂ)*Complex.I by
        unfold v offset;push_cast;ring,norm_mul,Complex.norm_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith
    refine (norm_sub_le_norm_sub_add_norm_sub _ (v*x) _).trans ((add_le_add he ?_).trans
      (show _ + (712/10^16+1/10^24) ≤ driftUnit by norm_num [driftUnit]))
    rw [← sub_mul,norm_mul,show ‖exactRoot 14 ^ i‖ = 1 from hx,mul_one]
    exact (norm_sub_le_norm_sub_add_norm_sub _ offset _).trans (add_le_add h₀ offset_dist)
  · have h₀ := (norm_sub_norm_le _ _).trans he
    have h₁ := (norm_sub_norm_le _ _).trans (show ‖v*x-power i (primitive 14)‖ ≤ 476/10^17 by
      rw [norm_sub_rev];exact he)
    rw [hw] at h₀ h₁
    have ht : 1 ≤ ‖v‖ := by nlinarith [norm_nonneg v,sq_nonneg a]
    have hb : ‖v‖ ≤ 1+1/10^24 := by
      nlinarith [pow_le_pow_left₀ ha hu 2,sq_nonneg (‖v‖-1)]
    have hl : 1-476/10^17 ≤ ‖power i (primitive 14)‖ := by linarith
    have hr : ‖power i (primitive 14)‖ ≤ 1+477/10^17 := by linarith
    rw [abs_le,radial]
    constructor
    · linarith only [pow_le_pow_left₀ (by norm_num) hl 2]
    · linarith only [pow_le_pow_left₀ (norm_nonneg _) hr 2]

theorem aligned14 (a : Plan p 14 (147/10^15)) :
    Aligned p.n (roots p.n 14) (exactRoot 14) orient := by
  have hr : exactRoot 14 ^ (2^14) = Complex.I := by
    rw [root_exp,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,
      show ((2^14:ℕ):ℝ) * angle 14 = Real.pi/2 by rw [angle,inv_pow]; push_cast; ring]
    simp
  have hd : p.n/2=2^14 := by rw [a.size];norm_num
  refine ⟨orient_norm,orient_gap,unit_root _,fun i _ => ?_,fun i _ => ?_⟩
  · rw [roots,hd,show exactRoot 14 ^ i = Complex.I^(i/2^14)*exactRoot 14^(i%2^14) by
      rw [← hr,← pow_mul,← pow_add,Nat.div_add_mod],mul_left_comm orient,← mul_sub,norm_mul,
      norm_pow,Complex.norm_I,one_pow,one_mul]
    exact (power_aligned _ (Nat.mod_lt i (by norm_num : 0 < 2^14))).1
  · rw [roots,hd,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul]
    exact (power_aligned _ (Nat.mod_lt i (by norm_num : 0 < 2^14))).2

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
