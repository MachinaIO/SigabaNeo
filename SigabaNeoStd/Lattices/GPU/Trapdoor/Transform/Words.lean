import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Dot

/-! # Unsigned butterflies on arbitrary input words -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxHeartbeats 1700000


local notation "B" => (2^64 : ℕ)
local notation "L" => (2^32 : ℕ)

/-- The first multiplication and the quotient estimate may have different
widths. The high bit of the difference is kept for a full-width prime. -/
def shoupWord (w m p a x sh : ℕ) :=
  let r := ((a*x)%m + m - (a*sh/w*p)%m)%m
  (if p ≤ r then r-p else r)%w

def times (p a x sh : ℕ) :=
  if 2^63 ≤ p then shoupWord B (B*B) p a x sh
  else if p < 2^31 ∧ a < L then shoupWord L L p a x (sh/L)
  else shoupWord B B p a x sh

def subMod64 (a b p : ℕ) := ((if a < b then p else 0) + (a+B-b)%B)%B

variable {w m p a x b sh : ℕ}

theorem diff_mod (hm : 0 < m) (hle : b ≤ a) :
    (a%m+m-b%m)%m = (a-b)%m := by
  have d : b%m ≤ a%m+m := (Nat.mod_lt b hm).le.trans (Nat.le_add_left ..)
  have eq : a%m+m-b%m ≡ a-b [MOD m] := by
    apply Nat.ModEq.add_right_cancel (show b%m ≡ b [MOD m] by simp [Nat.ModEq])
    rw [Nat.sub_add_cancel d,Nat.sub_add_cancel hle]
    simp [Nat.ModEq]
  exact eq

theorem shoupWord_eq (hp : 0 < p) (hw : p ≤ w) (hm : 2*p ≤ m) (ha : a < w) :
    shoupWord w m p a x (x*w/p) = a*x%p := by
  obtain ⟨le,lt,eq⟩ := Barrett.mul_shoup (x:=x) hp (hp.trans_le hw) ha
  unfold shoupWord
  dsimp only
  rw [diff_mod (by omega) le,Nat.mod_eq_of_lt (lt.trans_le hm),eq,
    Nat.mod_eq_of_lt ((Nat.mod_lt _ hp).trans_le hw)]

theorem times_eq (hp : 0 < p) (lim : p < B) (ha : a < B) (hx : x < p) :
    times p a x (Barrett.shoup x p) = a*x%p := by
  rw [times,Barrett.shoup_eq hp lim hx]
  split
  · exact shoupWord_eq hp lim.le (by omega) ha
  split
  · rename_i h
    have e : x*B/p/L = x*L/p := by
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm p,← Nat.div_div_eq_div_mul,
        show B = L*L by decide,← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide)]
    rw [e]
    exact shoupWord_eq hp (by omega) (by omega) h.2
  · exact shoupWord_eq hp lim.le (by omega) ha

theorem times_lt (p a x sh : ℕ) : times p a x sh < B := by
  unfold times
  split_ifs <;> exact (Nat.mod_lt _ (by decide)).trans_le (by decide)

theorem subMod64_eq (lim : p ≤ B) (ha : a < p) (hb : b < p) :
    subMod64 a b p = (a+p-b)%p := by
  unfold subMod64
  split
  · rw [Nat.mod_eq_of_lt (by omega : a+p-b < p)]
    omega
  · rw [show a+p-b = a-b+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : a-b < p)]
    omega

end SigabaNeo.Lattices.GPU.Trapdoor.Transform
