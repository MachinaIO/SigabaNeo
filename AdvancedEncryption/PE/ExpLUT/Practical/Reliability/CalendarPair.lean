import PE.ExpLUT.Practical.Reliability.CalendarUniform

/-! The two-limb cumulative table, carry, comparison and scaled lookup rank. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
/-- Unsigned pair arithmetic from fixed_point.cuh. -/
structure Pair where
  hi : UInt64
  lo : UInt64

namespace Pair

def value (p : Pair) := p.hi.toNat*2^64+p.lo.toNat
def less (x y : Pair) := x.hi < y.hi ∨ x.hi = y.hi ∧ x.lo < y.lo
instance (x y : Pair) : Decidable (less x y) := by unfold less; infer_instance

def add (x y : Pair) : Pair :=
  ⟨x.hi + y.hi + if x.lo+y.lo < x.lo then 1 else 0, x.lo+y.lo⟩

def rank (n : Pair) (u : UInt64) : Pair :=
  add ⟨Uniform.high n.hi u,n.hi*u⟩ ⟨0,Uniform.high n.lo u⟩

theorem less_iff (x y : Pair) : less x y ↔ value x < value y := by
  have := x.lo.toNat_lt
  have := y.lo.toNat_lt
  simp only [less,UInt64.lt_iff_toNat_lt,← UInt64.toNat_inj,value]
  omega

theorem add_eq (x y : Pair) (h : value x+value y < 2^128) :
    value (add x y) = value x + value y := by
  have := x.lo.toNat_lt
  have := y.lo.toNat_lt
  unfold value at *
  simp only [add,UInt64.lt_iff_toNat_lt,UInt64.toNat_add]
  split <;> norm_num <;> omega

theorem lo_gap (x y : Pair) (z : ℕ) (hz : z < 2^64) (he : value x = value y + z) :
    (x.lo - y.lo).toNat = z := by
  have := x.lo.toNat_lt
  have := y.lo.toNat_lt
  rw [UInt64.toNat_sub]
  unfold value at he
  omega

theorem rank_eq (n : Pair) (u : UInt64) : value (rank n u) = u.toNat * value n / 2^64 := by
  let a : Pair := ⟨Uniform.high n.hi u,n.hi*u⟩
  let b : Pair := ⟨0,Uniform.high n.lo u⟩
  have ha : value a = n.hi.toNat*u.toNat := by
    simp only [a,value,Uniform.high_eq,UInt64.toNat_mul]
    omega
  have hb : value b = n.lo.toNat*u.toNat / 2^64 := by
    simp [b,value,Uniform.high_eq]
  have he : value a + value b = u.toNat * value n / 2^64 := by
    rw [ha,hb,value, Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm u.toNat n.hi.toNat,
      Nat.mul_comm u.toNat n.lo.toNat]
    omega
  apply Eq.trans (add_eq a b _) he
  rw [he, Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)]
  have hn : value n < 2^128 := by
    have := n.hi.toNat_lt
    have := n.lo.toNat_lt
    unfold value
    omega
  rw [Nat.mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_lt hn u.toNat_lt

#print axioms rank_eq
#print axioms lo_gap
end Pair

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
