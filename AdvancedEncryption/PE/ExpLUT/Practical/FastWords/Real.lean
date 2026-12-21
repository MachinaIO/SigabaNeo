import PE.ExpLUT.Practical.FastWords.Scalar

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

def Rep (x : Q) (a : ℝ) := ∃ z, Good x z ∧ decode 64 z = a

variable {x y : Q} {a b : ℝ}

theorem decode_inj {a b : ℤ} (h : decode 64 a = decode 64 b) : a = b := by
  unfold decode at h
  exact_mod_cast (div_left_inj' (by positivity : (2:ℝ)^64 ≠ 0)).mp h

theorem Rep.good {z : ℤ} (h : Rep x (decode 64 z)) : Good x z := by
  obtain ⟨u,hu,e⟩ := h
  rwa [← decode_inj e]

theorem Rep.clean (h : Rep x a) : ¬ x.bad := by
  obtain ⟨_,h,_⟩ := h
  exact h.clean

theorem Rep.value (h : Rep x a) : decode 64 x.val = a := by
  obtain ⟨_,h,rfl⟩ := h
  rw [h.val]

theorem Rep.pos (h : Rep x a) (ha : 0 < a) : x.positive := by
  obtain ⟨z,h,rfl⟩ := h
  unfold decode at ha
  exact h.pos (by exact_mod_cast (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < 2^64)).mp ha)

theorem fits {z : ℤ} (h : |decode 64 z| < 2^64) : FitsZ z :=
  in_range (b := 64) h

theorem Rep.flip (h : Rep x a) : Rep x.flip (-a) := by
  obtain ⟨z,h,rfl⟩ := h
  exact ⟨_,h.flip,by simp [decode,neg_div]⟩

theorem Rep.plus (hx : Rep x a) (hy : Rep y b) (h : |a+b| < 2^64) :
    Rep (x.plus y) (a+b) := by
  obtain ⟨z,hx,rfl⟩ := hx
  obtain ⟨u,hy,rfl⟩ := hy
  exact ⟨_,hx.plus hy (fits (by rw [add_exact];exact h)),add_exact _ _ _⟩

theorem Rep.minus (hx : Rep x a) (hy : Rep y b) (h : |a-b| < 2^64) :
    Rep (x.minus y) (a-b) := by
  rw [sub_eq_add_neg] at h ⊢
  exact hx.plus hy.flip h

theorem trunc_abs (t : ℝ) : |quantize 64 t| ≤ |t| := by
  unfold quantize decode trunc
  split
  · rename_i h
    rw [abs_of_nonneg (div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr h) (by positivity))]
    exact ((div_le_iff₀ (by positivity)).mpr (Int.floor_le _)).trans (le_abs_self _)
  · rename_i h
    have hp : 0 ≤ -(t*2^64) := by linarith
    rw [Int.cast_neg,neg_div,abs_neg,
      abs_of_nonneg (div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hp) (by positivity))]
    exact (div_le_iff₀ (by positivity)).mpr
      ((Int.floor_le _).trans (by rw [← neg_mul];exact mul_le_mul_of_nonneg_right (neg_le_abs t) (by positivity)))

theorem Rep.times (hx : Rep x a) (hy : Rep y b) (h : |a*b| < 2^64) :
    Rep (x.times y) (quantize 64 (a*b)) := by
  obtain ⟨z,hx,rfl⟩ := hx
  obtain ⟨u,hy,rfl⟩ := hy
  exact ⟨_,hx.times hy (fits (by rw [mul_eq];exact (trunc_abs _).trans_lt h)),mul_eq _ _ _⟩

theorem Rep.over (hx : Rep x a) (hy : Rep y b) (hb : b ≠ 0) (h : |quantize 64 (a/b)| < 2^64) :
    Rep (x.over y) (quantize 64 (a/b)) := by
  obtain ⟨z,hx,rfl⟩ := hx
  obtain ⟨u,hy,rfl⟩ := hy
  have hu : u ≠ 0 := fun e => hb (by simp [e,decode])
  exact ⟨_,hx.over hy hu (fits (by rw [FixedPoint.div_eq _ _ _ hu];exact h)),FixedPoint.div_eq _ _ _ hu⟩

theorem Rep.sqrt (hx : Rep x a) (ha : 0 ≤ a) : Rep x.sqrt (root 64 a) := by
  obtain ⟨z,hx,rfl⟩ := hx
  have hz : 0 ≤ z := by
    rw [decode,le_div_iff₀ (by positivity),zero_mul] at ha
    exact_mod_cast ha
  exact ⟨_,hx.sqrt hz,raw_root _⟩

theorem repInt {z : ℤ} (hz : z.natAbs < R) : Rep (Q.int z) z := by
  refine ⟨_,int_good hz,?_⟩
  unfold decode rawOne
  push_cast
  field_simp
  norm_num

def q0 := Q.int 0
def q1 := Q.int 1

theorem repZero : Rep q0 0 := by simpa [q0] using repInt (z := 0) (by decide)
theorem repOne : Rep q1 1 := by simpa [q1] using repInt (z := 1) (by decide)

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
