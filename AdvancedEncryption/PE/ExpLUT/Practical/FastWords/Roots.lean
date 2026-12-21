import PE.ExpLUT.Practical.FastWords.Complex

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

def fraction (i : U) := Q.raw 0 i false

theorem frac_rep (i : U) : Rep (fraction i) (decode 64 i.val) := by
  have h := make_good (⟨i,0⟩ : Mag) false (err := False) id
  simp only [FixedPoint.Limbs.signed,Bool.false_eq_true,ite_false,FixedPoint.Limbs.Pair.val,
    Fin.val_zero,mul_zero,add_zero] at h
  exact ⟨_,h,rfl⟩

def halfRoot (x : Q) := (x.times (fraction (limb (2^63)))).sqrt

theorem half_rel {x : Q} {v : ℝ} (hx : Rep x v) (h : 0 ≤ v) (hu : v ≤ 2) :
    Rep (halfRoot x) (half v) := by
  have hh : Rep (fraction (limb (2^63))) 2⁻¹ := by
    have he : decode 64 (limb (2^63)).val = 2⁻¹ := by
      rw [show (limb (2^63)).val = 2^63 by decide]
      norm_num [decode]
    rw [← he];exact frac_rep _
  have he := hx.times hh (by rw [abs_of_nonneg (by positivity)];linarith)
  rw [← div_eq_mul_inv] at he
  exact he.sqrt (half_guard h hu).1.1

def primitiveC : ℕ → C
  | 0 => ⟨q0,q1⟩
  | k+1 => ⟨halfRoot (q1.plus (primitiveC k).re),halfRoot (q1.minus (primitiveC k).re)⟩

theorem prim_rel (k : ℕ) : Rel (primitiveC k) (primitive k) := by
  induction k with
  | zero => exact ⟨repZero,repOne⟩
  | succ k ih =>
    obtain ⟨h,h'⟩ := (primitive_guard k).1
    exact ⟨half_rel (repOne.plus ih.re (by rw [abs_lt];constructor <;> linarith))
      (by linarith) (by linarith),
      half_rel (repOne.minus ih.re (by rw [abs_lt];constructor <;> linarith))
      (by linarith) (by linarith)⟩

def firstQuad (d : ℕ) : ℕ → C
  | 0 => c1
  | i+1 => (firstQuad d i).times (primitiveC d)

theorem quad_rel (hd : d ≤ 14) {j : ℕ} (hj : j ≤ 16384) :
    Rel (firstQuad d j) (power j (primitive d)) := by
  induction j with
  | zero => exact rel1
  | succ j ih =>
    have ht := root_storage hd (show j ≤ 16384 by omega) 0
    rw [turnC,raw_power,raw_primitive] at ht
    have hp : ‖primitive d‖ ≤ 2 := by
      obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := primitive_guard d
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg h₁,abs_of_nonneg h₃];linarith
    exact (ih (by omega)).small (prim_rel d)
      ((mul_le_mul ht hp (norm_nonneg _) (by norm_num)).trans (by norm_num))

def turn (x : C) : ℕ → C
  | 0 => x
  | k+1 => ⟨(turn x k).im.flip,(turn x k).re⟩

theorem turn_rel {x : C} {v : ℂ} (h : Rel x v) (k : ℕ) :
    Rel (turn x k) (Complex.I^k*v) := by
  induction k with
  | zero => simpa [turn] using h
  | succ k ih =>
    rw [turn,pow_succ',mul_assoc]
    constructor
    · simpa only [Complex.I_mul_re] using ih.im.flip
    · simpa only [Complex.I_mul_im] using ih.re

def tableC (n d i : ℕ) := turn (firstQuad d (i%(n/2))) (i/(n/2))

theorem table_rel (hd : d ≤ 14) (hn : n = 2^(d+1)) (i : ℕ) :
    Rel (tableC n d i) (roots n d i) := by
  have hd' : 0 < n/2 := by rw [hn,pow_succ,Nat.mul_div_cancel _ (by decide)];positivity
  have hu : n/2 ≤ 16384 := by
    rw [hn,pow_succ,Nat.mul_div_cancel _ (by decide)]
    exact Nat.pow_le_pow_right (by decide) hd
  exact turn_rel (quad_rel hd ((Nat.mod_lt i hd').le.trans hu)) _

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
