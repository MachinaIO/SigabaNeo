import Mathlib.RingTheory.RootsOfUnity.Complex
import PE.ExpLUT.Practical.Source.Roots

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

theorem root_exp (d : ℕ) : exactRoot d = Complex.exp (angle d * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [exactRoot, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem primitive_sq {d : ℕ} (hn : p.n = 2*2^d) : IsPrimitiveRoot (exactRoot d ^ 2) p.n := by
  rw [root_exp, ← Complex.exp_nat_mul]
  convert Complex.isPrimitiveRoot_exp p.n (by rw [hn]; positivity) using 2
  rw [hn, angle, inv_pow]
  push_cast
  field_simp

theorem factor_root {d : ℕ} (hn : p.n = 2*2^d) (j i : Fin p.n) :
    idealRoots p d j i = (exactRoot d)^i.val * ((exactRoot d ^ 2)^i.val)^j.val := by
  have h : exactRoot d ^ (p.n/2) = Complex.I := by
    rw [root_exp, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, show ((p.n/2:ℕ):ℝ) * angle d = Real.pi/2 by
        rw [hn, Nat.mul_div_cancel_left _ (by decide : 0 < 2), angle, inv_pow]
        push_cast; field_simp]
    simp
  have hc : exactRoot d ^ (2*p.n) = 1 := by
    rw [pow_mul]; exact (primitive_sq hn).pow_eq_one
  unfold idealRoots
  dsimp only
  rw [← h, ← pow_mul, ← pow_add, Nat.div_add_mod, ← pow_eq_pow_mod _ hc,
    ← pow_mul, ← pow_mul, ← pow_add]
  congr 1; ring

theorem unimodular (z : ℂ) (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

theorem orthogonal {d : ℕ} (hn : p.n = 2*2^d) (i k : Fin p.n) :
    ∑ j, conj (idealRoots p d j i) * idealRoots p d j k = if i = k then (p.n:ℂ) else 0 := by
  by_cases e : i = k
  · subst k
    have h (j) : conj (idealRoots p d j i) * idealRoots p d j i = 1 :=
      unimodular _ (by simp [idealRoots, norm_pow, unit_root])
    simp [h]
  let w := exactRoot d ^ 2
  let z := conj (w^i.val) * w^k.val
  have hw : IsPrimitiveRoot w p.n := primitive_sq hn
  have hz : z ^ p.n = 1 := by
    unfold z
    rw [mul_pow, ← map_pow, pow_right_comm w, pow_right_comm w k.val,
      hw.pow_eq_one]; simp
  have ne : z ≠ 1 := by
    intro h
    have hn' := unimodular (w^i.val) (by simp [w,norm_pow,unit_root])
    have he : w^i.val = w^k.val := by
      calc
        _ = w^i.val * z := by rw [h,mul_one]
        _ = _ := by unfold z; rw [← mul_assoc, mul_comm _ (conj _), hn',one_mul]
    exact e (Fin.ext (hw.pow_inj i.isLt k.isLt he))
  have hs : (∑ j : Fin p.n, z^j.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => z^j), geom_sum_eq ne, hz, sub_self, zero_div]
  rw [ite_eq_right e]
  calc
    _ = (conj (exactRoot d ^ i.val) * exactRoot d ^ k.val) * ∑ j : Fin p.n, z^j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [factor_root hn, factor_root hn, map_mul, map_pow]
      unfold z w
      simp only [mul_pow,map_pow]; ring
    _ = 0 := by rw [hs,mul_zero]

theorem power_bound {d i : ℕ} {a e : ℝ}
    (he : ‖primitive d - exactRoot d‖ ≤ e)
    (ha : 0 ≤ a) (hs : (i:ℝ)*a ≤ 1/1000)
    (hb : 4*LDL.ulp 64 + 1.001*e ≤ a) :
    ‖power i (primitive d) - exactRoot d ^ i‖ ≤ i * a := by
  induction i with
  | zero => simp [power]
  | succ i ih =>
    push_cast at hs ⊢
    have h := ih (by linarith)
    let x := power i (primitive d)
    let y := exactRoot d ^ i
    have hy : ‖y‖ = 1 := by simp [y, norm_pow, unit_root]
    have hx : ‖x‖ ≤ 1.001 := by
      have t := norm_sub_norm_le x y
      change ‖x-y‖ ≤ _ at h
      linarith
    rw [power, pow_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (x*primitive d) _).trans ?_
    refine (add_le_add (times_err 64 x (primitive d))
      (norm_sub_le_norm_sub_add_norm_sub _ (x*exactRoot d) _)).trans ?_
    change 4 * LDL.ulp 64 + (‖x*primitive d-x*exactRoot d‖ + ‖x*exactRoot d-y*exactRoot d‖) ≤ _
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, unit_root, mul_one]
    exact (add_le_add le_rfl (add_le_add (mul_le_mul hx he (norm_nonneg _) (by norm_num)) h)).trans
      (by linarith)

structure Table (P : Profile p) (d : ℕ) (e : ℝ) : Prop where
  size : p.n = 2*2^d
  nonneg : 0 ≤ e
  small : e ≤ 1/1000
  near : ∀ j i, ‖P.roots j i - idealRoots p d j i‖ ≤ e
  zero : ∀ j i, i.val = 0 → P.roots j i = 1

theorem table (P : Profile p) (d : ℕ) (a e t : ℝ) (hn : p.n = 2*2^d)
    (hr : P.roots = quantizedRoots p d) (he : ‖primitive d - exactRoot d‖ ≤ t)
    (ha : 0 ≤ a) (hs : (2:ℝ)^d*a ≤ e) (hm : e ≤ 1/1000)
    (hb : 4*LDL.ulp 64 + 1.001*t ≤ a) : Table P d e := by
  refine ⟨hn, le_trans (by positivity) hs,hm,?_,?_⟩
  · intro j i
    let k := ((2*j.val+1)*i.val) % (2*p.n) % (p.n/2)
    have hk : k ≤ 2^d := by
      apply le_trans (Nat.mod_lt _ (by rw [hn, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; positivity : 0 < p.n/2)).le
      omega
    have hi : (k:ℝ)*a ≤ e := (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha).trans hs
    rw [hr]
    unfold quantizedRoots idealRoots
    dsimp only
    rw [← mul_sub, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact (power_bound he ha (hi.trans hm) hb).trans hi
  · intro j i hi
    simp [hr,quantizedRoots,hi,power]

theorem small_table_bound : Table smallProfile 3 (4/10^18) :=
  table _ _ (45/10^20) _ _ rfl rfl primitive3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [LDL.ulp])

theorem noisy_table_bound : Table noisyProfile 3 (4/10^18) :=
  table _ _ (45/10^20) _ _ rfl rfl primitive3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [LDL.ulp])

theorem calendar_table_bound : Table calendarProfile 14 (16/10^14) :=
  table _ _ (95/10^19) _ _ rfl rfl primitive14 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [LDL.ulp])

end
end AdvancedEncryption.ExpLUT.Practical.Source
