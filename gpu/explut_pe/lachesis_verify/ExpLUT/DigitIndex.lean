import ExpLUT.DigitCode

/-! Division by the production dimensions using the two signed high
multipliers. The lane bound is the two rows of 21 × 42 digits. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (Tower unroll Gives)

def divideValue (x m k : Nat) :=
  let h := AluOp.apply (.mulHi 32 true) [x,m]
  AluOp.apply (.add 32) [AluOp.apply (.shr 32 true) [h,k],AluOp.apply (.shr 32 false) [h,31]]

def divThree (x : Nat) :=
  let h := AluOp.apply (.mulHi 32 true) [x,1431655766]
  AluOp.apply (.add 32) [h,AluOp.apply (.shr 32 false) [h,31]]

private theorem toSmall {x : Nat} (hx : x < 2^31) : toInt 32 x = (x : Int) := by
  unfold toInt
  split <;> omega

private theorem high {x m : Nat} (hx : x < 1764) (hm : m < 2^31) :
    AluOp.apply (.mulHi 32 true) [x,m] = x*m/2^32 := by
  change ofInt 32 (toInt 32 x * toInt 32 m / 2^32) = _
  rw [toSmall (by omega),toSmall hm]
  have := Nat.mul_le_mul (show x ≤ 1764 by omega) (show m ≤ 2^31 by omega)
  unfold ofInt
  omega

private theorem smallShift {x k : Nat} (hx : x < 2^31) (hk : k < 32) :
    AluOp.apply (.add 32) [AluOp.apply (.shr 32 true) [x,k],AluOp.apply (.shr 32 false) [x,31]] =
      x / 2^k := by
  change (ofInt 32 (toInt 32 x / 2^(min (k%2^32) 32)) + ((x%2^32) >>> 31))%2^32 = _
  rw [show min (k%2^32) 32 = k by omega]
  have lift : (x : Int) / 2^k = ((x/2^k : Nat) : Int) := by simp
  rw [toSmall hx,Nat.shiftRight_eq_div_pow,lift]
  have small : x / 2^k < 2^32 := (Nat.div_le_self x _).trans_lt (by omega)
  rw [Nat.mod_eq_of_lt (by omega : x < 2^32),Nat.div_eq_of_lt hx,Nat.add_zero]
  have exactWord : ofInt 32 ((x/2^k : Nat) : Int) = x/2^k := by
    unfold ofInt
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast small),Int.toNat_natCast]
  rw [exactWord,Nat.mod_eq_of_lt small]

end Digit
open Digit

theorem product_div {x L : Nat} (hx : x < 1764) (shape : L = 4 ∨ L = 7) :
    divideValue x (magic L) (shift L+1) = x/(6*L) ∧
    divideValue x (magic L) (shift L) = x/(3*L) := by
  simp only [divideValue]
  rw [Digit.high hx (by rcases shape with rfl|rfl <;> decide)]
  have lt : x*magic L/2^32 < 2^31 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    rcases shape with rfl|rfl <;> simp [magic] <;> omega
  have k : Digit.shift L < 3 := by unfold Digit.shift; split <;> decide
  rw [smallShift lt (by omega : Digit.shift L+1 < 32),smallShift lt (by omega : Digit.shift L < 32),Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  rcases shape with rfl|rfl <;> simp only [magic,Digit.shift,ite_true,show ¬7 = (4 : Nat) by decide,ite_false] <;>
    constructor <;> apply Nat.div_eq_of_lt_le <;> omega

#print axioms product_div

theorem digit_div {x L : Nat} (hx : x < 882) (shape : L = 4 ∨ L = 7) :
    divideValue x (magic L) (shift L+1) = x/(6*L) ∧
    divideValue x (magic L) (shift L) = x/(3*L) :=
  product_div (by omega) shape

theorem digit_three {x : Nat} (hx : x < 21) : divThree x = x/3 := by
  have all : ∀ i : Fin 21, divThree i.val = i.val/3 := by decide +kernel
  exact all ⟨x,hx⟩

#print axioms digit_div
#print axioms digit_three
end ExpLUT
