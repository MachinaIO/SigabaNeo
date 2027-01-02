import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairing, twiddle indices and coverage at any power-of-two degree -/

namespace SigabaNeo.Lattices.NTT

set_option maxHeartbeats 1700000

/-- A stage partitions the polynomial into adjacent blocks of size `2*h`. -/
structure Pairing (n h : ℕ) : Prop where
  pos : 0 < h
  exact : 2*h ∣ n

def position (h k : ℕ) (b : Bool) := h*(2*(k/h)+b.toNat)+k%h
def butterfly (h i : ℕ) := h*(i/h/2)+i%h
def second (h i : ℕ) := decide (i/h%2 = 1)
def exponent (n h k : ℕ) := n/h*(k%h)
def half (n : ℕ) (inv : Bool) (step : ℕ) := if inv then step else n/(2*step)

namespace Pairing

variable {d n h i j k : ℕ} {a b : Bool}

theorem pow (hd : n = 2^d) (inv : Bool) (hi : i < d) : Pairing n (half n inv (2^i)) := by
  have hn : n = 2*2^i*2^(d-(i+1)) := by
    rw [← pow_succ',← pow_add,show i+1+(d-(i+1)) = d by omega,hd]
  unfold half
  split
  · exact ⟨by positivity,_,hn⟩
  · rw [show n/(2*2^i) = 2^(d-(i+1)) by
      rw [hn,Nat.mul_div_cancel_left _ (by positivity)]]
    exact ⟨by positivity,2^i,hn.trans (by ring)⟩

theorem quotient (hh : 0 < h) (k : ℕ) (b : Bool) :
    position h k b / h = 2*(k/h)+b.toNat := by
  rw [position,Nat.add_comm,Nat.add_mul_div_left _ _ hh,
    Nat.div_eq_of_lt (Nat.mod_lt _ hh),Nat.zero_add]

theorem rem (h k : ℕ) (b : Bool) : position h k b % h = k%h := by
  rw [position,Nat.mul_add_mod,Nat.mod_mod]

theorem owner (hh : 0 < h) (k : ℕ) (b : Bool) :
    butterfly h (position h k b) = k := by
  rw [butterfly,quotient hh,rem,show (2*(k/h)+b.toNat)/2 = k/h by cases b <;> simp; omega,
    Nat.div_add_mod]

theorem side (hh : 0 < h) (k : ℕ) (b : Bool) : second h (position h k b) = b := by
  rw [second,quotient hh]
  cases b <;> simp

theorem both (h i : ℕ) (hh : 0 < h) : position h (butterfly h i) (second h i) = i := by
  have q : butterfly h i / h = i/h/2 := by
    rw [butterfly,Nat.add_comm,Nat.add_mul_div_left _ _ hh,
      Nat.div_eq_of_lt (Nat.mod_lt _ hh),Nat.zero_add]
  have r : butterfly h i % h = i%h := by rw [butterfly,Nat.mul_add_mod,Nat.mod_mod]
  have e : 2*(i/h/2)+(second h i).toNat = i/h := by
    unfold second
    by_cases v : i/h%2 = 1 <;> simp [v] <;> omega
  rw [position,q,r,e,Nat.div_add_mod]

theorem injective (hh : 0 < h) (e : position h i a = position h j b) : i = j ∧ a = b :=
  ⟨by rw [← owner hh i a,e,owner hh],by rw [← side hh i a,e,side hh]⟩

theorem first (h k : ℕ) : position h k false = 2*k-k%h := by
  have := Nat.div_add_mod k h
  unfold position
  rw [Bool.toNat_false,Nat.add_zero,← Nat.mul_assoc,Nat.mul_comm h 2,Nat.mul_assoc]
  omega

theorem next (h k : ℕ) : position h k true = position h k false+h := by
  simp only [position,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,Nat.mul_succ]
  omega

theorem inside (u : Pairing n h) (hk : k < n/2) (b : Bool) : position h k b < n := by
  obtain ⟨hh,g,rfl⟩ := u
  have l : k < h*g := by rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hk; exact hk
  have e := (Nat.div_lt_iff_lt_mul hh).mpr (l.trans_eq (Nat.mul_comm h g))
  have t : 2*(k/h)+b.toNat+1 ≤ 2*g := by cases b <;> simp <;> omega
  have m := Nat.mul_le_mul_left h t
  rw [Nat.mul_succ,← Nat.mul_assoc h,Nat.mul_comm h 2] at m
  exact (Nat.add_lt_add_left (Nat.mod_lt k hh) _).trans_le m

theorem owner_lt (u : Pairing n h) (hi : i < n) : butterfly h i < n/2 := by
  obtain ⟨hh,g,rfl⟩ := u
  have h₁ : i/h < 2*g := (Nat.div_lt_iff_lt_mul hh).mpr (hi.trans_eq (by ring))
  have m := Nat.mul_le_mul_left h (show i/h/2+1 ≤ g by omega)
  rw [Nat.mul_succ] at m
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact (Nat.add_lt_add_left (Nat.mod_lt i hh) _).trans_le m

theorem exponent_lt (u : Pairing n h) (hn : 0 < n) (k : ℕ) : exponent n h k < n := by
  have le : h ≤ n := (show h ≤ 2*h by omega).trans (Nat.le_of_dvd hn u.exact)
  exact (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt k u.pos)
    (Nat.div_pos le u.pos)).trans_le (Nat.div_mul_le_self _ _)

end Pairing

end SigabaNeo.Lattices.NTT
