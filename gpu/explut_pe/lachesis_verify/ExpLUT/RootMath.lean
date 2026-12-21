import ExpLUT.Limbs
import Mathlib.Data.Nat.Sqrt

namespace ExpLUT
open Lachesis
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Root

/-- Search bracket before attempting the next of k remaining bits. -/
structure Ready (n k r : Nat) : Prop where
  align : 2^k ∣ r
  bound : r + 2^k ≤ 2^96
  lower : r^2 ≤ n
  upper : n < (r + 2^k)^2

def choose (n k r : Nat) := if (r + 2^k)^2 ≤ n then r + 2^k else r

def insertBit (j x : Nat) := AluOp.apply (.or 64) [shl 1 j, x]

/-- The two additions of the cross product and the carry flags in the PTX. -/
def m₀ (_x y : Nat) := hi y y
def m₁ (x y : Nat) := add (m₀ x y) (lo y x)
def m₂ (x y : Nat) := add (m₁ x y) (lo y x)
def c₁ (x y : Nat) := lt (m₁ x y) (m₀ x y)
def c₂ (x y : Nat) := lt (m₂ x y) (m₁ x y)
def u₀ (x : Nat) := lo x x
def u₁ (x y : Nat) := add (add (hi x y) (u₀ x)) (sel 1 0 (c₁ x y))
def u₂ (x y : Nat) := add (add (u₁ x y) (hi y x)) (sel 1 0 (c₂ x y))

def neq (x y : Nat) := AluOp.apply (.setp .ne 64 true) [x,y]
def eq64 (x y : Nat) := AluOp.apply (.setp .eq 64 true) [x,y]
def gt64 (x y : Nat) := AluOp.apply (.setp .gt 64 false) [x,y]
def ov (u v c : Nat) := AluOp.apply (.or 1)
  [lt v u, AluOp.apply (.and 1) [c, eq64 v u]]

structure Square (t x y : Nat) : Prop where
  first : neq (hi x x) 0 = 0
  second : ov (u₀ x) (u₁ x y) (c₁ x y) = 0
  third : ov (u₁ x y) (u₂ x y) (c₂ x y) = 0
  high : u₂ x y < B
  mid : m₂ x y < B
  low : lo y y < B
  value : t^2 = mag (u₂ x y) (m₂ x y)*B + lo y y

end Root
open Root

theorem Root.advance {n k r : Nat} (h : Ready n (k+1) r) :
    Ready n k (choose n k r) := by
  obtain ⟨ha,hb,hl,hh⟩ := h
  have hd := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ k)) ha
  rw [pow_succ] at hb hh
  unfold choose
  split
  · rename_i h
    refine ⟨dvd_add hd (dvd_refl _), by omega, h, ?_⟩
    rwa [show r + 2^k + 2^k = r + 2^k * 2 by omega]
  · exact ⟨hd, by omega, hl, by omega⟩

private theorem aligned_insert {j x : Nat} (hj : j < 64) (h : 2^(j+1) ∣ x)
    (hx : x < B) : insertBit j x = x + 2^j ∧ x + 2^j < B := by
  obtain ⟨z,rfl⟩ := h
  have ht : 2^j < 2^64 := Nat.pow_lt_pow_right (by decide) hj
  have hb : 2^(j+1)*z + 2^j < B := by
    obtain ⟨w, hw⟩ := Nat.pow_dvd_pow 2 hj
    change 2^(j+1)*z < 2^64 at hx
    rw [hw] at hx
    have hzw := Nat.lt_of_mul_lt_mul_left hx
    have hl := Nat.mul_le_mul_left (2^(j+1)) hzw
    rw [Nat.mul_succ] at hl
    unfold B
    rw [hw]
    have hp : 0 < 2^j := Nat.two_pow_pos _
    rw [pow_succ] at *
    omega
  refine ⟨?_, hb⟩
  change (((1 <<< Nat.min (j % 2^32) 64) % B ||| 2^(j+1)*z) % B) = _
  rw [Nat.mod_eq_of_lt (show j < 2^32 by omega), show Nat.min j 64 = j from Nat.min_eq_left hj.le,
    Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt ht, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j)),
    Nat.mod_eq_of_lt hb]

theorem Root.insertHigh {n j r : Nat} (h : Ready n (j+1) r) (hj : 64 ≤ j)
    (hl : j < 96) :
    insertBit (j-64) (r/B) = (r+2^j)/B ∧ r%B = (r+2^j)%B := by
  have hx := h.bound
  have hp : 2^j = B * 2^(j-64) := by rw [← Nat.pow_add, Nat.add_sub_of_le hj]
  have hd : 2^(j-64+1) ∣ r/B := by
    obtain ⟨z,hz⟩ := h.align
    rw [pow_succ, hp, Nat.mul_assoc, Nat.mul_assoc] at hz
    rw [hz, Nat.mul_div_cancel_left _ (by decide : 0 < B), pow_succ, ← Nat.mul_assoc]
    exact dvd_mul_right _ _
  have hs := (aligned_insert (by omega) hd (by unfold B; omega)).1
  rw [hp, Nat.add_mul_div_left _ _ (by decide : 0 < B), Nat.add_mul_mod_self_left]
  exact ⟨hs, rfl⟩

theorem Root.insertLow {n j r : Nat} (h : Ready n (j+1) r) (hj : j < 64) :
    r/B = (r+2^j)/B ∧ insertBit j (r%B) = (r+2^j)%B := by
  have hd : 2^(j+1) ∣ r%B := (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 hj)).mpr h.align
  obtain ⟨hi,hb⟩ := aligned_insert hj hd (Nat.mod_lt _ (by decide : 0 < B))
  unfold B at *
  omega

theorem Root.neq_eq {x y : Nat} (hx : x < B) (hy : y < B) :
    neq x y = if x = y then 0 else 1 := by
  simp [neq, AluOp.apply, Cmp.on, Cmp.test, toInt, B] at *
  split_ifs <;> omega

theorem Root.eq64_eq {x y : Nat} (hx : x < B) (hy : y < B) :
    eq64 x y = if x = y then 1 else 0 := by
  simp [eq64, AluOp.apply, Cmp.on, Cmp.test, toInt, B] at *
  split_ifs <;> omega

theorem Root.lt_eq {x y : Nat} (hx : x < B) (hy : y < B) :
    lt x y = if x < y then 1 else 0 := by
  simp [lt, AluOp.apply, Cmp.on, Cmp.test, B] at *
  split_ifs <;> omega

theorem Root.gt_eq {x y : Nat} (hx : x < B) (hy : y < B) :
    gt64 x y = if y < x then 1 else 0 := by
  simp [gt64, AluOp.apply, Cmp.on, Cmp.test, B] at *
  split_ifs <;> omega

private theorem ov_zero {u v p m : Nat} (hu : u < B) (hv : v < B)
    (h : u + sel 1 0 (lt p m) ≤ v) : ov u v (lt p m) = 0 := by
  rw [ov, Root.lt_eq hv hu, Root.eq64_eq hv hu, ite_eq_right (by omega : ¬ v < u)]
  by_cases he : v = u
  · rw [ite_eq_left he]
    have hz : lt p m = 0 := by
      change u + (if lt p m = 0 then 0 else 1) ≤ v at h
      split at h <;> omega
    rw [hz]
    rfl
  · rw [ite_eq_right he]
    simp [AluOp.apply]

theorem Root.square {t : Nat} (ht : t < 2^96) : Square t (t/B) (t%B) := by
  let x := t/B
  let y := t%B
  have hx : x < 2^32 := by unfold x B; omega
  have hx' : x < B := by unfold B; omega
  have hy : y < B := Nat.mod_lt _ (by decide : 0 < B)
  have hxx : x*x < 2^32 * 2^32 := Nat.mul_lt_mul_of_lt_of_lt hx hx
  change x*x < B at hxx
  have hxy : hi x y = x*y/B := high hx' hy
  have hyx : hi y x = x*y/B := by rw [high hy hx', Nat.mul_comm]
  have hyy : m₀ x y = y*y/B := high hy hy
  have hm : m₀ x y < B := by
    rw [hyy]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul_of_lt_of_lt hy hy)
  have hlow : lo y x < B := Nat.mod_lt _ (by decide : 0 < B)
  have hm' : m₁ x y < B := Nat.mod_lt _ (by decide : 0 < B)
  have hc₁ : sel 1 0 (c₁ x y) = (m₀ x y + lo y x)/B := carry_eq hm hlow
  have hc₂ : sel 1 0 (c₂ x y) = (m₁ x y + lo y x)/B := carry_eq hm' hlow
  have hs : t^2 = x*x*B*B + 2*(x*y)*B + y*y := by
    calc
      t^2 = (B*x+y)^2 := congrArg (· ^ 2) (Nat.div_add_mod t B).symm
      _ = _ := by ring
  have hsq : t^2 < 2^192 := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
  have hw : u₀ x = x*x := Nat.mod_eq_of_lt hxx
  have hm₁ : m₁ x y = (m₀ x y + lo y x)%B := rfl
  have hm₂ : m₂ x y = (m₁ x y + lo y x)%B := rfl
  have hlo : lo y x = x*y%B := by change y*x%B = _; rw [Nat.mul_comm]
  have hll : lo y y = y*y%B := rfl
  have full : t^2 =
      (u₀ x + hi x y + sel 1 0 (c₁ x y) + hi y x + sel 1 0 (c₂ x y))*B*B +
      m₂ x y*B + lo y y := by
    rw [hw, hxy, hyx, hc₁, hc₂, hm₂, hm₁, hlo, hyy, hll]
    rw [hs]
    unfold B
    clear * - x y
    omega
  have hu₁ : u₁ x y = u₀ x + hi x y + sel 1 0 (c₁ x y) := by
    change ((_ + _)%B + _)%B = _
    unfold B at *
    omega
  have hu₂ : u₂ x y = u₁ x y + hi y x + sel 1 0 (c₂ x y) := by
    change ((_ + _)%B + _)%B = _
    unfold B at *
    omega
  have hv : u₁ x y < B := Nat.mod_lt _ (by decide : 0 < B)
  have hz : u₂ x y < B := Nat.mod_lt _ (by decide : 0 < B)
  change Square t x y
  have hc : u₀ x + sel 1 0 (lt (m₁ x y) (m₀ x y)) ≤ u₁ x y := by rw [hu₁]; exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  have hd : u₁ x y + sel 1 0 (lt (m₂ x y) (m₁ x y)) ≤ u₂ x y := by rw [hu₂]; exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  refine ⟨?_, ov_zero (show u₀ x < B by omega) hv hc, ov_zero hv hz hd,
    hz, Nat.mod_lt _ (by decide : 0 < B), Nat.mod_lt _ (by decide : 0 < B), ?_⟩
  · rw [high hx' hx', Nat.div_eq_of_lt hxx]
    rfl
  · rw [← hu₁, ← hu₂] at full
    rw [full, mag, Nat.add_mul]

#print axioms Root.advance
#print axioms Root.insertHigh
#print axioms Root.insertLow
#print axioms Root.neq_eq
#print axioms Root.eq64_eq
#print axioms Root.lt_eq
#print axioms Root.gt_eq
#print axioms Root.square
end ExpLUT
