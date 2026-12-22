import PE.ExpLUT.Practical.PackedRing.Basis

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
def high (r m x w : ℕ) := x*(w*r/m)/r

theorem error_bound {r x w : ℕ} (hr : 0 < r) (hm : 0 < m) (hx : x < r) :
    high r m x w*m ≤ x*w ∧ x*w < high r m x w*m + 2*m := by
  let p := w*r/m
  let q := high r m x w
  have h₁ : p*m ≤ w*r := Nat.div_mul_le_self _ _
  have h₂ : w*r < p*m+m := by
    have z := Nat.lt_mul_div_succ (w*r) hm
    rw [Nat.mul_comm _ (_+1),add_mul,one_mul] at z
    exact z
  have h₃ : q*r ≤ x*p := Nat.div_mul_le_self _ _
  have h₄ : x*p < q*r+r := by
    have z := Nat.lt_mul_div_succ (x*p) hr
    rw [Nat.mul_comm _ (_+1),add_mul,one_mul] at z
    exact z
  change q*m ≤ _ ∧ _ < q*m+_
  constructor
  · apply le_of_mul_le_mul_right _ hr
    linarith only [Nat.mul_le_mul_left x h₁,Nat.mul_le_mul_right m h₃]
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le r)
    linarith only [Nat.mul_le_mul_left x h₂.le,Nat.mul_le_mul_right m h₄.le,
      Nat.mul_lt_mul_of_pos_right hx hm]

def wrapSub (r x y : ℕ) := (x%r+r-y%r)%r

theorem wrap_exact {x y r : ℕ} (h : y ≤ x) (hb : x-y < r) :
    wrapSub r x y = x-y := by
  have he : (x%r+r-y%r)%r = ((x-y)%r) := by
    have ha : y%r ≤ x%r+r := by have := Nat.mod_lt y (by omega : 0 < r);omega
    apply Nat.ModEq.add_right_cancel' y
    unfold Nat.ModEq
    rw [Nat.sub_add_cancel h,← Nat.add_mod_mod,Nat.sub_add_cancel ha,Nat.add_mod_right,Nat.mod_mod]
  exact he.trans (Nat.mod_eq_of_lt hb)

def shoup (r m x w pre : ℕ) := cut m (wrapSub r (x*w) (x*pre/r*m))

theorem shoup_eq {r x w : ℕ} (h : Valid m) (hr : 2*m ≤ r) (hx : x < r) :
    shoup r m x w (w*r/m) = (x*w)%m := by
  obtain ⟨hl,hu⟩ := error_bound (w := w) (by omega) (pos h) hx
  have hb : x*w-high r m x w*m < 2*m := by omega
  unfold high at hl hb
  rw [shoup,wrap_exact hl (hb.trans_le hr),cut_eq hb]
  conv_rhs => rw [← Nat.sub_add_cancel hl,Nat.add_mul_mod_self_right]

def recip (m : ℕ) := (2^64-1)/m
def rest (m : ℕ) := (2^64-1)%m+1

theorem reciprocal (h : Valid m) :
    rest m < m ∧ 2^64 = recip m*m + rest m ∧ recip m = 2^64/m := by
  have hm := pos h
  have h₀ : ¬m ∣ 2^64 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) ((prime h).dvd_of_dvd_pow hd)
    have := limits h
    omega
  have he : 2^64 = recip m*m + rest m := by
    unfold recip rest
    rw [mul_comm]
    have := Nat.mod_add_div (2^64-1) m
    omega
  have hu : rest m < m := by
    have hh : rest m ≤ m := Nat.mod_lt _ hm
    by_contra hn
    exact h₀ ⟨recip m+1,by rw [mul_add,mul_one,mul_comm m];omega⟩
  refine ⟨hu,he,?_⟩
  rw [he,mul_comm,Nat.mul_add_div hm,Nat.div_eq_of_lt hu,add_zero]

def approx (m x : ℕ) := x*recip m/2^64
def factor (m w : ℕ) :=
  let x := w*rest m
  let h := approx m x
  w*recip m+h+if m ≤ x-h*m then 1 else 0

theorem approx_spec (h : Valid m) (hx : a < 2^64) :
    approx m a*m ≤ a ∧ a < approx m a*m+2*m := by
  have he := error_bound (w := 1) (by decide) (pos h) hx
  simpa only [approx,high,(reciprocal h).2.2,one_mul,mul_one] using he

theorem recover (h : Valid m) (hx : a < 2^64) :
    approx m a + (if m ≤ a-approx m a*m then 1 else 0) = a/m := by
  obtain ⟨hl,hu⟩ := approx_spec h hx
  symm
  apply Nat.div_eq_of_lt_le
  all_goals split <;> simp only [add_mul,one_mul,zero_mul] <;> omega

theorem factor_eq (h : Valid m) (hw : b < m) : factor m b = b*2^64/m := by
  have hu := (limits h).2
  have hx : b*rest m < 2^64 :=
    (Nat.mul_lt_mul_of_lt_of_lt (hw.trans hu) ((reciprocal h).1.trans hu)).trans (by decide)
  unfold factor
  dsimp only
  rw [add_assoc,recover h hx]
  conv_rhs => rw [(reciprocal h).2.1,mul_add,← mul_assoc,mul_comm (b*recip m),
    Nat.mul_add_div (pos h)]

def mul32 (m a b : ℕ) := shoup (2^32) m a b (factor m b >>> 32)
def mul64 (m a b : ℕ) := shoup (2^64) m a b (factor m b)

theorem pre_hi (h : Valid m) (hb : b < m) : factor m b >>> 32 = b*2^32/m := by
  rw [Nat.shiftRight_eq_div_pow,factor_eq h hb,Nat.div_div_eq_div_mul,mul_comm m,
    ← Nat.div_div_eq_div_mul,show 64 = 32+32 by rfl,pow_add,← mul_assoc,
    Nat.mul_div_cancel _ (by decide)]

theorem mul32_eq (h : Valid m) (ha : a < 2^32) (hb : b < m) : mul32 m a b = a*b%m := by
  rw [mul32,pre_hi h hb,shoup_eq h (by have := limits h;omega) ha]

theorem mul64_eq (h : Valid m) (ha : a < 2^64) (hb : b < m) : mul64 m a b = a*b%m := by
  rw [mul64,factor_eq h hb,shoup_eq h (by have := limits h;omega) ha]

variable {x y : ZMod m}

theorem Rep.times (h : Rep m a x) (g : Rep m b y) (hm : Valid m) :
    Rep m (mul32 m a b) (x*y) := by
  rw [mul32_eq hm (by have := limits hm;have := h.fit;omega) g.fit]
  exact ⟨Nat.mod_lt _ (pos hm),by rw [ZMod.natCast_mod,Nat.cast_mul,h.eq,g.eq]⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
