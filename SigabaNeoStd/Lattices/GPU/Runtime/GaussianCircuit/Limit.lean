import SigabaNeoStd.Lattices.GPU.Runtime.GaussianDouble

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


variable {v : Input} {q : Ratio} {n cap x : ℕ}

theorem shifted_valid (h : Valid v) (u : q.Valid v) (hc : cap < B) (n : ℕ) :
    (Ratio.shift v.denom cap q n).Valid v := by
  induction n generalizing q with
  | zero => exact u
  | succ n ih =>
    rw [Ratio.shift]
    split
    · exact u
    · exact ih (doubleBound h u (by omega))

private def amount (q : Ratio) (d : ℕ) := q.whole*d+q.rem

private theorem double_amount (q : Ratio) (d : ℕ) :
    amount (q.twice d) d = amount q d * 2 := by
  unfold amount Ratio.twice
  dsimp only
  by_cases e : d ≤ 2*q.rem
  · simp only [decide_eq_true e,ite_true,Bool.toNat_true,Nat.add_mul,Nat.mul_assoc 2 q.whole d,Nat.one_mul]
    omega
  · simp only [decide_eq_false e,Bool.false_eq_true,ite_false,Bool.toNat_false,
      Nat.add_zero,Nat.mul_assoc 2 q.whole d]
    omega

private theorem zero_shift (hd : 0 < v.denom) (cap n : ℕ) :
    Ratio.shift v.denom cap ⟨0,0⟩ n = ⟨0,0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have z : Ratio.twice ⟨0,0⟩ v.denom = ⟨0,0⟩ := by
      simp [Ratio.twice,Nat.not_le.mpr hd]
    rw [Ratio.shift,ite_eq_right (Nat.not_lt_zero _),z,ih]

private theorem enough_shift (h : Valid v) (u : q.Valid v) (hc : cap < B)
    (k : ℕ) (room : k ≤ n)
    (enough : (cap+1)*v.denom ≤ amount q v.denom * 2^k) :
    Ratio.shift v.denom cap q n = Ratio.shift v.denom cap q k := by
  induction k generalizing q n with
  | zero =>
    have big : cap < q.whole := by
      by_contra! l
      have := Nat.mul_le_mul_right v.denom l
      have := u.2
      rw [pow_zero,mul_one,Nat.succ_mul,amount] at enough
      omega
    cases n with
    | zero => rfl
    | succ n => rw [Ratio.shift,Ratio.shift,ite_eq_left big]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Ratio.shift,Ratio.shift]
      split
      · rfl
      · apply ih (doubleBound h u (by omega)) (Nat.le_of_succ_le_succ room)
        rw [double_amount,Nat.mul_assoc,← pow_succ']
        exact enough

/-- With a 64-bit cap and a denominator of at most 127 bits, further
doublings cannot change the result after 192 steps. Zero is stationary. -/
theorem trim_shift (h : Valid v) (u : q.Valid v) (hc : cap < B) (n : ℕ) :
    Ratio.shift v.denom cap q n = Ratio.shift v.denom cap q (min n 192) := by
  rcases Nat.le_total n 192 with small|large
  · rw [min_eq_left small]
  rw [min_eq_right large]
  by_cases zero : amount q v.denom = 0
  · rw [amount,Nat.add_eq_zero_iff] at zero
    have e : q.whole = 0 :=
      (Nat.mul_eq_zero.mp zero.1).resolve_right h.denom.1.ne'
    have : q = ⟨0,0⟩ := by cases q; simp_all
    rw [this,zero_shift h.denom.1,zero_shift h.denom.1]
  · apply enough_shift h u hc _ large
    have l := Nat.mul_le_mul (show cap+1 ≤ B from hc) h.denom.2
    exact l.trans ((by decide : B * 2^127 ≤ 2^192).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero zero)))

theorem ratio_valid (h : Valid v) (hx : x < B) (hc : cap < B) :
    (v.ratio x cap).Valid v :=
  shifted_valid h (ratioBound h hx) hc _

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
