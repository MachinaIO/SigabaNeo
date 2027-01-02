import Mathlib.Tactic

/-! Integer reduction for the runtime CRT moduli. The input may occupy the
whole 128-bit register, including the carry from a preceding product batch. -/

namespace SigabaNeo.Lattices.GPU.Barrett

set_option maxHeartbeats 1200000

local notation "B" => (2^64 : ℕ)

def reciprocal (p : ℕ) := (B*B-1)/p

/-- Middle limbs of the product, as computed in `Reciprocal::estimate`.
Both limbs of the estimate are kept, even for primes above 2^63. -/
def estimate (x mu : ℕ) : ℕ :=
  let a := x%B
  let b := x/B
  let lo := mu%B
  let hi := mu/B
  let mid := a*hi + (a*lo)/B
  let cross := b*lo + mid%B
  b*hi + mid/B + cross/B

theorem fits_mid {a b c : ℕ} (ha : a < B) (hb : b < B) (hc : c < B) :
    a*b+c < B*B := by
  have := Nat.mul_le_mul (show a ≤ B-1 by omega) (show b ≤ B-1 by omega)
  omega

theorem estimate_eq (x mu : ℕ) : estimate x mu = x*mu/(B*B) := by
  let a := x%B
  let b := x/B
  let lo := mu%B
  let hi := mu/B
  let m := a*hi+(a*lo)/B
  let c := b*lo+m%B
  have hx : a + B*b = x := Nat.mod_add_div _ _
  have hu : lo + B*hi = mu := Nat.mod_add_div _ _
  have h : x*mu = a*lo + B*(a*hi+b*lo) + B*B*(b*hi) := by
    calc
      _ = (a+B*b)*(lo+B*hi) := by rw [hx,hu]
      _ = _ := by ring
  have eq : x*mu/(B*B) = b*hi+m/B+c/B := by
    have hm : m = a*hi+(a*lo)/B := rfl
    have hc : c = b*lo+m%B := rfl
    omega
  rw [eq]
  rfl

def quotient (x p : ℕ) := x*reciprocal p/(B*B)

theorem estimate_quotient (x p : ℕ) : estimate x (reciprocal p) = quotient x p := estimate_eq _ _

/-- The estimate loses less than two modulus units before correction. -/
theorem bounds {x p : ℕ} (hx : x < B*B) (hp : 0 < p) :
    quotient x p*p ≤ x ∧ x < quotient x p*p + 2*p := by
  let r := reciprocal p
  let e := quotient x p
  have low : r*p ≤ B*B := le_trans (Nat.div_mul_le_self _ _) (by decide)
  have high : B*B ≤ r*p + p := by
    have h := Nat.div_add_mod (B*B-1) p
    have := Nat.mod_lt (B*B-1) hp
    rw [Nat.mul_comm] at h
    unfold r reciprocal
    omega
  have elo : e*(B*B) ≤ x*r := Nat.div_mul_le_self _ _
  have ehi : x*r < e*(B*B)+B*B := by unfold e quotient r; omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < B*B by decide)
    calc
      _ = e*(B*B)*p := by change e*p*(B*B) = _; ring
      _ ≤ x*r*p := Nat.mul_le_mul_right _ elo
      _ ≤ x*(B*B) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left x low
  · apply Nat.lt_of_mul_lt_mul_right (a := B*B)
    calc
      _ ≤ x*(r*p + p) := Nat.mul_le_mul_left x high
      _ = x*r*p + x*p := by ring
      _ < (e*(B*B)+B*B)*p + (B*B)*p :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right ehi hp) (Nat.mul_lt_mul_of_pos_right hx hp)
      _ = _ := by change _ = (e*p+2*p)*(B*B); ring

def difference (x p : ℕ) : ℕ := x - estimate x (reciprocal p)*p

def reduce (x p : ℕ) : ℕ :=
  let r := difference x p
  if p ≤ r then r-p else r

def shoup (x p : ℕ) : ℕ :=
  let t := estimate (x*B) (reciprocal p)
  (t + if p ≤ x*B - t*p then 1 else 0)%B

variable {x p : ℕ} (hp : 0 < p) (hlim : p < B)
include hp

/-- No borrow is lost in the 128-bit subtraction. Unlike a one-word
implementation, this works even where the remainder needs a 65th bit. -/
theorem registers (hx : x < B*B) :
    let t := estimate x (reciprocal p)
    t < B*B ∧ t*p ≤ x ∧ difference x p < 2*p := by
  obtain ⟨lo,hi⟩ := bounds hx hp
  simp only [difference,estimate_quotient]
  have := Nat.le_mul_of_pos_right (quotient x p) hp
  omega

theorem reduce_eq (hx : x < B*B) : reduce x p = x%p := by
  obtain ⟨lo,hi⟩ := bounds hx hp
  have h : x%p = (x-quotient x p*p)%p := by
    calc
      _ = (x-quotient x p*p + quotient x p*p)%p := congrArg (·%p) (Nat.sub_add_cancel lo).symm
      _ = _ := by simp [Nat.add_mod]
  simp only [reduce,difference,estimate_quotient,h]
  split
  · rename_i hge
    rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt (by omega)]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

include hlim

theorem shoup_eq (hx : x < p) : shoup x p = x*B/p := by
  have h : x*B < B*B := Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
  obtain ⟨lo,hi⟩ := bounds h hp
  have lt : x*B/p < B := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [Nat.mul_comm B]; exact Nat.mul_lt_mul_of_pos_right hx (by decide))
  simp only [shoup,estimate_quotient]
  split
  · rename_i ge
    have he : quotient (x*B) p + 1 = x*B/p := by
      apply le_antisymm
      · rw [Nat.le_div_iff_mul_le hp,Nat.succ_mul]; omega
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul,Nat.succ_mul]; omega
    rw [he,Nat.mod_eq_of_lt lt]
  · have he : quotient (x*B) p = x*B/p := by
      apply le_antisymm ((Nat.le_div_iff_mul_le hp).mpr lo)
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]; omega
    rw [Nat.add_zero,he,Nat.mod_eq_of_lt lt]

omit hlim in
/-- Both word sizes use this estimate. The temporary remainder may have
one more bit than the modulus. -/
theorem mul_shoup {a w : ℕ} (hw : 0 < w) (ha : a < w) :
    let t := a * (x*w/p) / w
    let u := a*x-t*p
    t*p ≤ a*x ∧ u < 2*p ∧ (if p ≤ u then u-p else u) = a*x%p := by
  let q := x*w/p
  let t := a*q/w
  have h0 : t*w ≤ a*q := Nat.div_mul_le_self _ _
  have h1 : a*q < t*w+w := by
    have h := Nat.div_add_mod (a*q) w
    rw [Nat.mul_comm] at h
    have := Nat.mod_lt (a*q) hw
    unfold t
    omega
  have h2 : q*p ≤ x*w := Nat.div_mul_le_self _ _
  have h3 : x*w < q*p+p := by
    have h := Nat.div_add_mod (x*w) p
    rw [Nat.mul_comm] at h
    have := Nat.mod_lt (x*w) hp
    unfold q
    omega
  have hl : t*p ≤ a*x := by
    apply Nat.le_of_mul_le_mul_right _ hw
    calc
      _ = t*w*p := by ring
      _ ≤ a*q*p := Nat.mul_le_mul_right _ h0
      _ ≤ _ := by rw [Nat.mul_assoc,Nat.mul_assoc a x]; exact Nat.mul_le_mul_left _ h2
  have hu : a*x < t*p + 2*p := by
    apply Nat.lt_of_mul_lt_mul_right (a := w)
    calc
      _ = a*(x*w) := Nat.mul_assoc _ _ _
      _ ≤ a*(q*p+p) := Nat.mul_le_mul_left _ h3.le
      _ = a*q*p + a*p := by ring
      _ < (t*w+w)*p + w*p :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right h1 hp)
          (Nat.mul_lt_mul_of_pos_right ha hp)
      _ = _ := by ring
  have eq : (a*x-t*p)%p = a*x%p := by
    calc
      _ = (a*x-t*p+t*p)%p := by simp [Nat.add_mod]
      _ = _ := by rw [Nat.sub_add_cancel hl]
  refine ⟨hl,by change a*x-t*p < _; omega,?_⟩
  change (if p ≤ a*x-t*p then a*x-t*p-p else a*x-t*p) = _
  rw [← eq]
  split
  · rename_i h
    rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

end SigabaNeo.Lattices.GPU.Barrett
