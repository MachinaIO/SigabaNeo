import ExpLUT.FlowFactorFrequencies

/-! Signed wide multiplication with nonnegative narrow operands. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 1500000

theorem factor_mul_wide (x k : Nat) (hx : x < 2^31) (hk : k < 2^31) :
    AluOp.apply (.mulWide 32 true) [x,k] = k*x := by
  have h : x*k < 2^64 :=
    calc
      _ ≤ 2^31 * 2^31 := Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hk)
      _ < _ := by decide
  have sx : toInt 32 x = x := by
    unfold toInt
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ite_eq_left hx
  have sk : toInt 32 k = k := by
    unfold toInt
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ite_eq_left hk
  change ofInt 64 (toInt 32 x * toInt 32 k) = k*x
  rw [sx,sk,← Int.natCast_mul,Nat.mul_comm k x]
  unfold ofInt
  omega

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_mul_wide
end ExpLUT
