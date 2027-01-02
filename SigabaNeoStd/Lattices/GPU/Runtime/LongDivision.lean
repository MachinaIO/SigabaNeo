import SigabaNeoStd.Lattices.GPU.Runtime.LongWord

namespace SigabaNeo.Lattices.GPU.Runtime.LongWord
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {x y a b c m n p k j : ℕ}

/-! A step of long division consumes the current word and the remainder
from the next higher word. The quotient fits in one machine word. -/

def rest (p x j : ℕ) := x/B^j%p
def chunk (p x j : ℕ) := part x j+B*rest p x (j+1)

theorem decomposition (p x j : ℕ) :
    x/B^j = chunk p x j+p*(B*(x/B^(j+1)/p)) := by
  rw [splitAt,chunk,rest,add_assoc,mul_left_comm p B,← mul_add,add_comm (_%p),
    Nat.div_add_mod]

theorem bound (hp : 0 < p) (x j : ℕ) : chunk p x j < B*p := by
  have f := fits x j
  have l : rest p x (j+1) < p := Nat.mod_lt _ hp
  unfold chunk;omega

theorem division (hp : 0 < p) (x j : ℕ) :
    chunk p x j/p = part (x/p) j ∧ chunk p x j%p = rest p x j := by
  have b := (Nat.div_lt_iff_lt_mul hp).mpr (bound hp x j)
  rw [part,Digits.digit,rest,Nat.div_div_eq_div_mul,mul_comm p,← Nat.div_div_eq_div_mul,
    decomposition p x j,Nat.add_mul_div_left _ _ hp,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]
  exact ⟨rfl,rfl⟩

theorem divide (hp : 0 < p) (lim : p < B) (x j : ℕ) :
    Wide.extendedDivide (part x j) (rest p x (j+1)) p =
      (part (x/p) j,rest p x j) := by
  have eq : (part x j,rest p x (j+1)) = limbs (chunk p x j) := by
    rw [limbs,base,chunk,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (fits ..),
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (fits ..),zero_add]
  rw [Wide.extended_eq (fits ..),eq,Wide.divide_eq
    ((bound hp x j).trans_le (Nat.mul_le_mul_left B lim.le)) hp lim
    ((Nat.div_lt_iff_lt_mul hp).mpr (bound hp x j)),(division hp x j).1,(division hp x j).2]

theorem fullBase (x j : ℕ) :
    rest B x (j+1) = part (x/B) j ∧ part x j = rest B x j := by
  rw [rest,part,Digits.digit,pow_succ B j,Nat.div_div_eq_div_mul,mul_comm B (B^j)]
  exact ⟨rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Runtime.LongWord
