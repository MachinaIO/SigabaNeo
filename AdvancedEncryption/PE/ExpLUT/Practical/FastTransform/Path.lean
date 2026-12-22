import PE.ExpLUT.Practical.FastTransform.Wiring

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

def phase (w : Twiddle) (d j : ℕ) := if j < 2^d then w d (j%2^d) else -w d (j%2^d)

/-- Exact linear coefficient through the unrounded network with the
implemented twiddles. The inverse uses a separate coefficient matrix. -/
def path (w : Twiddle) : ℕ → ℕ → ℕ → ℂ
  | 0, _, _ => 1
  | d+1, j, i =>
    path w d (j%2^d) (i/2) * (if i%2 = 0 then 1 else phase w d j)

def linear (w : Twiddle) (d : ℕ) (x : RowData) (j : ℕ) :=
  ∑ i ∈ Finset.range (2^d), path w d j i * x i

theorem split_sum (f : ℕ → ℂ) (d : ℕ) : (∑ i ∈ Finset.range (2*d), f i) =
    (∑ i ∈ Finset.range d, f (2*i)) + (∑ i ∈ Finset.range d, f (2*i+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,ih,
      Finset.sum_range_succ,Finset.sum_range_succ]
    abel

theorem linear_step (w : Twiddle) (x : RowData) (j : ℕ) :
    linear w (d+1) x j = select j (2^d)
      (linear w d (fun i => x (2*i)) (j%2^d))
      (linear w d (fun i => x (2*i+1)) (j%2^d) * w d (j%2^d)) := by
  unfold linear
  rw [pow_succ',split_sum, Finset.sum_mul]
  simp only [path,Nat.mul_add_mod,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_add_div (by decide : 0 < 2),Nat.mod_eq_of_lt (by decide : 1 < 2),
    Nat.div_eq_of_lt (by decide : 1 < 2), add_zero, ite_true,one_ne_zero,ite_false,mul_one]
  unfold select phase
  split <;> simp [*,mul_right_comm, Finset.sum_neg_distrib,sub_eq_add_neg]

def Accurate (w : Twiddle) (e : ℝ) : ℕ → ℂ → Prop
  | 0, _ => True
  | d+1, q => (∀ j < 2^(d+1), ‖phase w d j - q^j‖ ≤ e) ∧
      q^(2^d) = -1 ∧ Accurate w e d (q^2)

variable {w : Twiddle} {e : ℝ} {q : ℂ}

theorem phase_norm (h : Accurate w e (d+1) q) (hq : ‖q‖ = 1) (he : e ≤ 1/1000)
    {j : ℕ} (hj : j < 2^d) : ‖w d j‖ ≤ 1.001 := by
  rw [Accurate] at h
  have hh := h.1 j (by rw [pow_succ]; omega)
  rw [phase,ite_eq_left hj,Nat.mod_eq_of_lt hj] at hh
  have hu : ‖q^j‖ = 1 := by simp [norm_pow,hq]
  linarith [norm_sub_norm_le (w d j) (q^j)]

theorem path_bound (h : Accurate w e d q) (hq : ‖q‖ = 1) (he : 0 ≤ e)
    (hs : d*e ≤ (1/2000:ℝ)) {j i : ℕ} (hj : j < 2^d) (hi : i < 2^d) :
    ‖path w d j i - (q^j)^i‖ ≤ d*(1.001*e) := by
  induction d generalizing i j q with
  | zero =>
    have hi' : i = 0 := by simpa using hi
    simp [hi',path]
  | succ d ih =>
    rw [Accurate] at h
    rw [pow_succ] at hi
    push_cast at hs ⊢
    have ht : ((q^2)^(j%2^d)) = (q^j)^2 := by
      rw [pow_right_comm q j, ← pow_eq_pow_mod j (show (q^2)^(2^d) = 1 from by
        rw [pow_right_comm,h.2.1];norm_num)]
    have hv := ih h.2.2 (by simp [norm_pow,hq]) (by linarith) (Nat.mod_lt j (by positivity))
      (show i/2 < 2^d by omega)
    rw [ht] at hv
    let v := path w d (j%2^d) (i/2)
    have hu : ‖v‖ ≤ 1.001 := by
      have hb := norm_sub_norm_le v (((q^j)^2)^(i/2))
      simp only [norm_pow,hq,one_pow] at hb
      unfold v at hb ⊢;linarith
    rw [path]
    split
    next hi' =>
      rw [mul_one]
      rw [← pow_mul,show 2*(i/2) = i by omega] at hv
      linarith
    next hi' =>
      have ht' : (q^j)^i = ((q^j)^2)^(i/2) * q^j := by
        rw [← pow_mul (q^j) 2,← pow_succ,show 2*(i/2)+1 = i by omega]
      rw [ht']
      refine (norm_sub_le_norm_sub_add_norm_sub _ (v * q^j) _).trans ?_
      change ‖v * _ - v * _‖ + ‖v * _ - _‖ ≤ _
      rw [← mul_sub,← sub_mul,norm_mul,norm_mul,norm_pow,hq,one_pow,mul_one]
      exact (add_le_add (mul_le_mul hu (h.1 j hj) (norm_nonneg _) (by norm_num)) hv).trans
        (by linarith)

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
