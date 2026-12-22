import PE.ExpLUT.Practical.PackedRing.Launch

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
theorem prod48 (ha : a < 2^24) (hb : b < 2^24) : a*b < 2^48 :=
  by have h := Nat.mul_lt_mul_of_lt_of_lt ha hb;exact h

theorem pair_words (h : Valid m) (ha : a < m) (hb : b < m) :
    a+b < 2*m ∧ b ≤ a+m ∧ a+m < 2^25 ∧ a+m-b < 2*m ∧ a*b < 2^48 := by
  have := limits h
  exact ⟨by omega,by omega,by omega,by omega,prod48 (by omega) (by omega)⟩

theorem recip_bounds (h : Valid m) : 0 < rest m ∧ rest m < m ∧ recip m < 2^64 :=
  ⟨Nat.succ_pos _,(reciprocal h).1,
    Nat.lt_succ_of_le (Nat.div_le_self (2^64-1) m)⟩

theorem factor_bounds (h : Valid m) (hb : b < m) :
    let x := b*rest m
    let u := approx m x
    x < 2^48 ∧ u*m ≤ x ∧ x-u*m < 2*m ∧ b*recip m + u ≤ factor m b ∧
    factor m b < 2^64 ∧ factor m b >>> 32 < 2^32 := by
  have h₁ := (limits h).2
  have hx := prod48 (hb.trans h₁) ((reciprocal h).1.trans h₁)
  obtain ⟨hl,hu⟩ := approx_spec h (show b*rest m < 2^64 by omega)
  have hw : factor m b < 2^64 := by
    rw [factor_eq h hb,Nat.div_lt_iff_lt_mul (pos h),mul_comm (2^64)]
    exact Nat.mul_lt_mul_of_pos_right hb (by decide)
  exact ⟨hx,hl,by omega,Nat.le_add_right _ _,hw,by rw [Nat.shiftRight_eq_div_pow];omega⟩

theorem shoup_words {r : ℕ} (h : Valid m) (hr : r=2^32 ∨ r=2^64) (ha : a < r) (hb : b < m) :
    let pre := b*r/m
    let q := a*pre/r
    pre < r ∧ a*pre < r*r ∧ q < r ∧ q*m ≤ a*b ∧
      wrapSub r (a*b) (q*m) < 2*m ∧ shoup r m a b pre < m := by
  have hp : 0 < r := by omega
  have h₁ := limits h
  have hs : 2*m ≤ r := by omega
  have he : b*r/m < r := by
    rw [Nat.div_lt_iff_lt_mul (pos h),mul_comm r]
    exact Nat.mul_lt_mul_of_pos_right hb hp
  obtain ⟨hl,hu⟩ := error_bound (w := b) hp (pos h) ha
  unfold high at hl hu
  have hh := Nat.mul_lt_mul_of_lt_of_lt ha he
  exact ⟨he,hh,(Nat.div_lt_iff_lt_mul hp).mpr hh,hl,
    by rw [wrap_exact hl (by omega)];omega,by rw [shoup_eq h hs ha];exact Nat.mod_lt _ (pos h)⟩

/-- Includes the final squaring in the C++ for-loop increment. -/
def BinarySafe (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | 0,_,e,v => e = 0 ∧ v < m
  | k+1,x,e,v => e = 0 ∧ v < m ∨
    x*x < 2^48 ∧ v*x < 2^48 ∧ BinarySafe m k (x*x%m) (e/2) (if e%2 = 1 then v*x%m else v)

theorem binary_safe {v : ℕ} (h : Valid m) (ha : a < 2^24) (he : b < 2^k) (hv : v < m) :
    BinarySafe m k a b v := by
  induction k generalizing a b v with
  | zero => exact ⟨by simpa using he,hv⟩
  | succ k ih =>
    rw [pow_succ] at he
    have hl := (limits h).2
    refine Or.inr ⟨prod48 ha ha,prod48 (hv.trans hl) ha,
      ih ((Nat.mod_lt _ (pos h)).trans hl) (by omega) ?_⟩
    split
    · exact Nat.mod_lt _ (pos h)
    · exact hv

def SearchSafe (m : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0,_,w => w < m ∧ BinarySafe m 24 w N 1 ∧ power m w N = m-1
  | k+1,a,w => w < m ∧ BinarySafe m 24 w N 1 ∧
    (power m w N ≠ m-1 → a < 12 ∧ BinarySafe m 24 a ((m-1)/65536) 1 ∧
      SearchSafe m k (a+1) (power m a ((m-1)/65536)))

theorem search_safe (h : Valid m) : SearchSafe m 10 2 1 := by
  have hh (k a w : ℕ) (hk : a+k ≤ 12) (hw : w < m)
      (he : power m (search m k a w) N = m-1) : SearchSafe m k a w := by
    have ht := limits h
    have hb := binary_safe h (a := w) (k := 24) (b := N) (by omega) (by decide) (prime h).one_lt
    induction k generalizing a w with
    | zero => exact ⟨hw,hb,he⟩
    | succ k ih =>
      refine ⟨hw,hb,fun hn => ⟨by omega,binary_safe h (by omega) (by omega) (prime h).one_lt,?_⟩⟩
      rw [search,ite_eq_right hn] at he
      have hw' := (power_rep h a (a := (m-1)/65536) (by omega)).fit
      exact ih _ _ (by omega) hw' he
        (binary_safe h (hw'.trans ht.2) (by decide) (prime h).one_lt)
  exact hh 10 2 1 (by decide) (prime h).one_lt (searched _ h).2

theorem init_guards (h : Valid m) :
    4096/2 < m ∧ m < 2^31 ∧ m%(2*N) = 1 ∧ 4096 < m ∧ m ≤ 4096*4096 ∧
    ∀ d : ℕ, 3 ≤ d → d*d ≤ m → m%d ≠ 0 ∧ (d+2)*(d+2) < 2^64 := by
  have ht := limits h
  refine ⟨by omega,by omega,(valid_all _ h).2.2,by omega,by omega,?_⟩
  intro d hd hh
  have hu : d < m := by nlinarith
  refine ⟨fun he => ?_,by nlinarith⟩
  rcases (prime h).eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero he) with he|he <;> omega

theorem table_safe (h : Valid m) (ht : Valid t) (j : ℕ) :
    BinarySafe m 24 N (m-2) 1 ∧ BinarySafe m 24 t (m-2) 1 ∧
    inverse m t < m ∧ twiddle m j * psi m < 2^48 ∧
    factor m (twiddle m j) < 2^64 ∧ prefixProd m (calendar.qPrimes.take j)*t < 2^48 := by
  have hl := (limits h).2
  have hu := (limits ht).2
  have hw := (twiddle_rep h j).fit
  exact ⟨binary_safe h (by decide) (by omega) (prime h).one_lt,
    binary_safe h hu (by omega) (prime h).one_lt,(power_rep h t (a := m-2) (by omega)).fit,
    prod48 (hw.trans hl) ((searched _ h).1.trans hl),(factor_bounds h hw).2.2.2.2.1,
    prod48 ((prefix_rep h _).fit.trans hl) hu⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
