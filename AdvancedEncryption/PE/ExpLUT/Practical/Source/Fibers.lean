import PE.ExpLUT.Practical.Source.Affinity

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable [DecidableEq ι] {Q R : Matrix ι ι ℝ} {N : ℕ} {u : Accuracy}

def meanWeight (Q R : Matrix ι ι ℝ) (x : ι → ℤ) := kernel (midpoint Q R (realVec x))
def smooth : ℝ := 1 + 1/2^133
def meanLoss (u : Accuracy) (ι : Type) [Fintype ι] :=
  (0.1251*u.d^2)*((Fintype.card ι:ℝ)*1.001)
def scoreWeight (Q : Matrix ι ι ℝ) (N : ℕ) (x : ι → ℤ) :=
  ∑' i, ENNReal.ofReal (score Q N i x)*weight Q x

theorem mixed_sum (hp : Q.PosDef) (hr : R.PosDef) (hw : Wide (precisionSum Q R))
    (hc : Fintype.card ι ≤ 2^24) (z : ι → ℤ) :
    ∑' x, weight Q x * weight R (z-x) * kernel (gain Q R (realVec z)) ≤
      ENNReal.ofReal smooth * ∑' x, meanWeight Q R x * meanWeight Q R (z-x) := by
  let H := precisionSum Q R
  let a := (1/2:ℝ) • realVec z
  let b := a + displacement Q R (realVec z)
  let k := kernel (quad H (realVec z)/4)
  have sub (x : ι → ℤ) : realVec (z-x) = realVec z-realVec x := by ext; simp [realVec]
  have he (x) : weight Q x * weight R (z-x) * kernel (gain Q R (realVec z)) =
      kernel (quad H (realVec x-b))*k := by
    rw [weight,weight,sub,← kernel_add,← kernel_add,gain_fiber hp hr,kernel_add]
  have hm (x) : meanWeight Q R x * meanWeight Q R (z-x) =
      kernel (quad H (realVec x-a))*k := by
    rw [meanWeight,meanWeight,sub,← kernel_add,midpoint_fiber hp hr,kernel_add]
  simp_rw [he,hm]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right,← mul_assoc]
  exact mul_le_mul_left (shifted_ratio hw hc b a) _

theorem kernel_extra (v g a : ℝ) (ha : 0 ≤ a) (hg : g/2 ≤ a) :
    kernel v ≤ kernel v * kernel g + ENNReal.ofReal a * kernel v := by
  rw [← kernel_add,kernel,kernel,← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show -(v+g)/2 = -g/2 + -v/2 by ring,Real.exp_add]
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-g/2)) (Real.exp_pos (-v/2)).le,
    mul_le_mul_of_nonneg_right hg (Real.exp_pos (-v/2)).le]

theorem score_eq (Q : Matrix ι ι ℝ) (N : ℕ) (x : ι → ℤ) :
    (∑ i, score Q N i x) = (N:ℝ)^2*((Q⁻¹ *ᵥ realVec x) ⬝ᵥ (Q⁻¹ *ᵥ realVec x)) := by
  simp only [score,dotProduct,mul_pow,← Finset.mul_sum]
  simp only [sq]


def mixed (Q R : Matrix ι ι ℝ) (x y : ι → ℤ) :=
  weight Q x * weight R y * kernel (gain Q R (realVec (x+y)))

theorem pair_extra (v g t a : ℝ) (hg : 0 ≤ g) (ht : 0 ≤ t) (ha : (g+t)/2 ≤ a) :
    2*kernel v ≤ kernel v * kernel g + kernel v * kernel t + ENNReal.ofReal a * kernel v := by
  have he := add_le_add (kernel_extra v g (g/2) (by positivity) le_rfl)
    (kernel_extra v t (t/2) (by positivity) le_rfl)
  rw [← two_mul,add_add_add_comm,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _))

theorem point_mix (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N) (hg : Floor R N)
    (h : Nearby u Q R N) (hd : 0 < u.d) (hu : u.d ≤ 1/1001) (x y : ι → ℤ) :
    2*(weight Q x * weight R y) ≤ mixed Q R x y + mixed Q R x (-y) +
      ENNReal.ofReal (0.1251*u.d^2) *
        (scoreWeight Q N x * weight R y + weight Q x * scoreWeight R N y) := by
  have sx (Q : Matrix ι ι ℝ) (z : ι → ℤ) : 0 ≤ ∑ i, score Q N i z :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eq (Q : Matrix ι ι ℝ) (z : ι → ℤ) :
      scoreWeight Q N z = ENNReal.ofReal (∑ i,score Q N i z) * weight Q z := by
    rw [scoreWeight,ENNReal.tsum_mul_right,tsum_fintype,ENNReal.ofReal_sum_of_nonneg
      (fun i _ => (show 0 ≤ score Q N i z from sq_nonneg _))]
  have he : (gain Q R (realVec (x+y))+gain Q R (realVec (x+ -y)))/2 ≤
      0.1251*u.d^2*((∑ i,score Q N i x)+(∑ i,score R N i y)) := by
    rw [score_eq,score_eq,show realVec (x+y) = realVec x+realVec y by ext;simp [realVec],
      show realVec (x+ -y) = realVec x-realVec y by ext;simp [realVec,sub_eq_add_neg]]
    exact gain_pair hp hr hf hg h hd hu _ _
  have hs : (precisionSum Q R).PosDef := hp.inv.add hr.inv
  have ht := pair_extra (quad Q⁻¹ (realVec x) + quad R⁻¹ (realVec y)) _ _ _
    (nonneg_quad hs _) (nonneg_quad hs _) he
  rw [kernel_add,ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sx _ _) (sx _ _)] at ht
  have hy : weight R (-y) = weight R y := by
    simp only [weight,show realVec (-y) = -realVec y by ext;simp [realVec],
      quad,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  rw [mixed,mixed,hy,eq,eq,weight,weight]
  refine ht.trans (add_le_add le_rfl (le_of_eq ?_))
  ring

theorem score_weight (hp : Q.PosDef) (hf : Floor Q N) (hn : 1000 ≤ (N:ℝ)^2)
    (f : (∑' x, weight Q x) ≠ ∞) :
    (∑' x, scoreWeight Q N x) ≤ ENNReal.ofReal ((Fintype.card ι:ℝ)*1.001) *
      ∑' x, weight Q x := by
  unfold scoreWeight
  rw [tsum_comm,tsum_fintype,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,mul_assoc]
  refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal 1.001 * ∑' x,weight Q x) ?_).trans
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
  intro i _
  have ht := mul_le_mul_left (score_sum hp hf hn f i) (∑' x, weight Q x)
  simp only [PMF.normalize_apply, ← ENNReal.tsum_mul_right, mul_assoc,
    ENNReal.inv_mul_cancel (weight_pos Q) f, mul_one] at ht
  exact ht

omit [Fintype ι] [DecidableEq ι] in
theorem sum_pair (F : (ι → ℤ) → (ι → ℤ) → ℝ≥0∞) :
    (∑' z, ∑' x, F x (z-x)) = ∑' x, ∑' y, F x y := by
  rw [tsum_comm]
  exact tsum_congr fun x => (Equiv.subRight x).tsum_eq (F x)

omit [Fintype ι] [DecidableEq ι] in
theorem sum_product (p q : (ι → ℤ) → ℝ≥0∞) :
    (∑' z, ∑' x, p x*q (z-x)) = (∑' x,p x)*(∑' y,q y) := by
  rw [sum_pair (fun x y => p x*q y)]
  simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

theorem total_mix (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N) (hg : Floor R N)
    (h : Nearby u Q R N) (hd : 0 < u.d) (hu : u.d ≤ 1/1001) (hn : 1000 ≤ (N:ℝ)^2) (hc : Fintype.card ι ≤ 2^24)
    (f : (∑' x, weight Q x) ≠ ∞) (g : (∑' x, weight R x) ≠ ∞) :
    let Z := (∑' x,weight Q x)*(∑' y,weight R y)
    Z ≤ ENNReal.ofReal smooth * (∑' x,meanWeight Q R x)^2 +
      ENNReal.ofReal (meanLoss u ι)*Z := by
  intro Z
  have he : (∑' x, ∑' y,mixed Q R x y) ≤
      ENNReal.ofReal smooth * (∑' x,meanWeight Q R x)^2 := by
    rw [← sum_pair,sq,← sum_product,← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    simp only [mixed,add_sub_cancel]
    exact mixed_sum hp hr (precision_wide hp hr hf hg hn) hc z
  have hy (x : ι → ℤ) : (∑' y, mixed Q R x (-y)) = ∑' y, mixed Q R x y :=
    (Equiv.neg _).tsum_eq (mixed Q R x)
  have hm := tsum_le_tsum fun x => tsum_le_tsum fun y => point_mix hp hr hf hg h hd hu x y
  simp_rw [tsum_add,ENNReal.tsum_mul_left,tsum_add,hy,ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right] at hm
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  rw [mul_add,two_mul (ENNReal.ofReal smooth * _)]
  refine hm.trans (add_le_add (add_le_add he he) ?_)
  rw [meanLoss,ENNReal.ofReal_mul (show 0 ≤ 0.1251*u.d^2 by positivity)]
  refine le_trans (mul_le_mul_right (add_le_add (mul_le_mul_left (score_weight hp hf hn f) _)
    (mul_le_mul_right (score_weight hr hg hn g) _)) _) ?_
  unfold Z
  exact le_of_eq (by ring)

end
end AdvancedEncryption.ExpLUT.Practical.Source
