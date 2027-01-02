import SigabaNeoStd.Lattices.GPU.Runtime.Mixed

namespace SigabaNeo.Lattices.GPU.Runtime.Mixed
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

/-! Rounding may be computed while consuming digits from least to most
significant. Each division only sees one digit and the preceding quotient.
The sole extra state needed for ties is the carry from doubling. -/

variable {w q x y r t : ℕ}

theorem carry_iff (_hw : 0 < w) (hr : r < w) (q x : ℕ) :
    (w*q ≤ 2*(w*x+r)) ↔ q ≤ 2*x+(decide (w ≤ 2*r)).toNat := by
  rw [mul_add,mul_left_comm 2 w x]
  by_cases yes : w ≤ 2*r
  · rw [decide_eq_true yes,Bool.toNat_true]
    constructor
    · intro le
      by_contra! lt
      have a := Nat.mul_le_mul_left w lt
      rw [Nat.mul_succ,Nat.mul_succ] at a
      omega
    · intro le
      have a := Nat.mul_le_mul_left w le
      rw [Nat.mul_succ] at a
      omega
  · rw [decide_eq_false yes,Bool.toNat_false,Nat.add_zero]
    constructor
    · intro le
      by_contra! lt
      have a := Nat.mul_le_mul_left w lt
      rw [Nat.mul_succ] at a
      omega
    · intro le
      exact (Nat.mul_le_mul_left w le).trans (Nat.le_add_right ..)

namespace Series
variable {s : Series} {k : ℕ}

def numerator (s : Series) (t k : ℕ) := s.digit k*t+s.quotient t k
def remainder (s : Series) (t k : ℕ) := s.numerator t k%s.q k

theorem Positive.advance (h : s.Positive k) (t : ℕ) :
    s.quotient t (k+1) = s.numerator t k/s.q k := by
  rw [quotient,weight,← Nat.div_div_eq_div_mul,step,mul_add,
    show t*(s.weight k*s.digit k) = s.weight k*(s.digit k*t) by ring,
    Nat.add_mul_div_left _ _ h.pos,numerator,quotient,add_comm]

theorem Positive.rest (h : s.Positive k) (t : ℕ) :
    t*s.value (k+1)%s.weight (k+1) =
      s.weight k*s.remainder t k+t*s.value k%s.weight k := by
  have a := Nat.div_add_mod (t*s.value (k+1)) (s.weight (k+1))
  change s.weight (k+1)*s.quotient t (k+1)+_ = _ at a
  rw [h.advance] at a
  have b := congrArg (s.weight k * ·) (Nat.div_add_mod (s.numerator t k) (s.q k))
  rw [mul_add,← mul_assoc,← weight] at b
  change _ + s.weight k*s.remainder t k = _ at b
  conv at b => rhs; rw [numerator,mul_add]
  have c := Nat.div_add_mod (t*s.value k) (s.weight k)
  change s.weight k*s.quotient t k+_ = _ at c
  suffices s.weight (k+1)*(s.numerator t k/s.q k) + t*s.value (k+1)%s.weight (k+1) =
      s.weight (k+1)*(s.numerator t k/s.q k) +
        (s.weight k*s.remainder t k+t*s.value k%s.weight k) from Nat.add_left_cancel this
  rw [a,← add_assoc,b,add_assoc,c,step];ring

theorem Positive.half_step (h : s.Positive k) (t : ℕ) :
    s.half t (k+1) = carry (s.q k) (s.remainder t k) (s.half t k) := by
  rw [half,h.rest,weight,carry,half]
  exact decide_eq_decide.mpr (carry_iff h.pos (Nat.mod_lt _ h.pos) _ _)

theorem Positive.sign_step (h : s.Positive (k+1)) :
    s.negative (k+1) = carry (s.q k) (s.digit k) (s.negative k) := by
  have u := h.take (Nat.le_succ _)
  have e : s.remainder 1 k = s.digit k := by
    rw [remainder,numerator,quotient,one_mul,mul_one,Nat.div_eq_of_lt u.below,
      add_zero,Nat.mod_eq_of_lt (s.digit_lt (h k (Nat.lt_succ_self k)))]
  rw [← h.sign,u.half_step,u.sign,e]

theorem initial (s : Series) (t : ℕ) : s.quotient t 0 = 0 ∧ s.half t 0 = false := by
  simp [quotient,half,value,weight]

end Series

end SigabaNeo.Lattices.GPU.Runtime.Mixed
