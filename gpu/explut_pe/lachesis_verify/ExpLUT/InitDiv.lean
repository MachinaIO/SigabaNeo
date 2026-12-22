import ExpLUT.InitFront

/-! Signed-high reciprocal sequences for both compact companion widths.
The proof uses the lane bound only. No package, slot, shift, or parity
information is assumed in the input. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Companion

def mode (b : Bool) : Mode := ⟨.companion,b⟩
def J (b : Bool) := if b then 42 else 24
def magic (b : Bool) := if b then 818089009 else 715827883
def shift (b : Bool) := if b then 3 else 2
def squareMagic (b : Bool) := if b then 1246611823 else 954437177
def squareShift (b : Bool) := if b then 9 else 7
def slot (b : Bool) (i : Nat) := i/J b % J b
def pkg (b : Bool) (i : Nat) := i/(J b*J b)
def route (b : Bool) (i : Nat) := pkg b i-1
def splitPC (b : Bool) := if b then 2960 else 2429

def Quot (x m k : Nat) :=
  let h := AluOp.apply (.mulHi 32 true) [x,m]
  AluOp.apply (.add 32) [AluOp.apply (.shr 32 true) [h,k],
    AluOp.apply (.shr 32 false) [h,31]]

theorem quotient {x m k : Nat} (hx : x < 7056) (hm : m < 2^31) (hk : k < 32) :
    Quot x m k = x*m/(2^32*2^k) := by
  have small {n : Nat} (hn : n < 2^31) : toInt 32 n = (n : Int) := by
    unfold toInt
    split <;> omega
  have bound := Nat.mul_le_mul (show x ≤ 7056 by omega) (show m ≤ 2^31 by omega)
  have high : AluOp.apply (.mulHi 32 true) [x,m] = x*m/2^32 := by
    change ofInt 32 (toInt 32 x * toInt 32 m / 2^32) = _
    rw [small (by omega),small hm]
    unfold ofInt
    omega
  unfold Quot
  rw [high,← Nat.div_div_eq_div_mul]
  let y := x*m/2^32
  have hy : y < 2^31 := by unfold y; omega
  change (ofInt 32 (toInt 32 y / 2^(min (k%2^32) 32)) + ((y%2^32) >>> 31))%2^32 = _
  rw [show min (k%2^32) 32 = k by omega]
  have lift : (y : Int) / 2^k = ((y/2^k : Nat) : Int) := by simp
  rw [small hy,Nat.shiftRight_eq_div_pow,lift]
  have a : y / 2^k < 2^32 := (Nat.div_le_self y _).trans_lt (by omega)
  rw [Nat.mod_eq_of_lt (by omega : y < 2^32),Nat.div_eq_of_lt hy,Nat.add_zero]
  have exactWord : ofInt 32 ((y/2^k : Nat) : Int) = y/2^k := by
    unfold ofInt
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast a),Int.toNat_natCast]
  rw [exactWord,Nat.mod_eq_of_lt a]

theorem divJ (b : Bool) {i : Nat} (bound : i < 7056) :
    Quot i (magic b) (shift b) = i/J b := by
  rw [quotient bound (by cases b <;> decide) (by cases b <;> decide)]
  cases b <;> simp [magic,shift,J] <;> apply Nat.div_eq_of_lt_le <;> omega

theorem divSq (b : Bool) {i : Nat} (bound : i < 7056) :
    Quot i (squareMagic b) (squareShift b) = pkg b i := by
  rw [quotient bound (by cases b <;> decide) (by cases b <;> decide)]
  cases b <;> simp [pkg,J,squareMagic,squareShift] <;> apply Nat.div_eq_of_lt_le <;> omega

theorem size {b : Bool} {i : Nat} (hi : i < (mode b).n) :
    i < 7056 ∧ pkg b i < 4 ∧ slot b i < J b ∧ route b i < 3 ∧
    (i < 2*(J b*J b) ↔ pkg b i < 2) ∧ (route b i = 0 ↔ pkg b i < 2) := by
  cases b <;> simp [mode,Mode.n,Mode.L,J,pkg,slot,route] at * <;> omega

def divide (d src m k : Nat) : Code := [
  (none,.alu (.mulHi 32 true) d [.reg src,.imm m]),
  (none,.alu (.shr 32 false) (d+1) [.reg d,.imm 31]),
  (none,.alu (.shr 32 true) (d+2) [.reg d,.imm k]),
  (none,.alu (.add 32) (d+3) [.reg (d+2),.reg (d+1)])]

def divRF (r : RF) (d x m k out : Nat) :=
  let h := AluOp.apply (.mulHi 32 true) [x,m]
  stamp r d [h,AluOp.apply (.shr 32 false) [h,31],AluOp.apply (.shr 32 true) [h,k],out]

theorem divider {w : World} {r : RF} {d src m k x y : Nat}
    (source : r src = some x) (eq : Quot x m k = y) :
    Block w r (divide d src m k) (divRF r d x m k y) := by
  let h := AluOp.apply (.mulHi 32 true) [x,m]
  let u := AluOp.apply (.shr 32 false) [h,31]
  let v := AluOp.apply (.shr 32 true) [h,k]
  unfold divide
  refine Block.cons (alu [x,m] h ?_ rfl rfl rfl) ?_
  · simp [arg,source]
  refine Block.cons (alu [h,31] u ?_ rfl rfl rfl) ?_
  · simp [arg,put_same]
  refine Block.cons (alu [h,k] v ?_ rfl rfl rfl) ?_
  · simp [arg,put_same,put_lt _ _ (Nat.lt_succ_self d)]
  refine Block.cons (alu [v,u] y ?_ rfl rfl eq) Block.nil
  simp [arg,put_same,put_lt _ _ (by omega : d+1 < d+2)]

end Companion
end ExpLUT.InitPTX
