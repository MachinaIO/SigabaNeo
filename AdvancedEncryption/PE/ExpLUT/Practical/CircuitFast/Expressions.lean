import PE.ExpLUT.Practical.CircuitFast.Signed

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast.Emit
open Std Std.Tactic.BVDecide
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {m n d w : ℕ}
/-- Two's complement vectors. bits counts the magnitude bits in addition
to a sign bit. Every operation widens before applying modular arithmetic. -/
structure ZExpr where
  bits : ℕ
  term : BVExpr (bits+1)

namespace ZExpr
variable (σ : BVExpr.Assignment)
def value (x : ZExpr) := (x.term.eval σ).toInt
def lit (z : ℤ) : ZExpr := ⟨z.natAbs.size,.const (BitVec.ofInt _ z)⟩

theorem noWrap {z : ℤ} (h : z.natAbs < 2^w) : z.bmod (2^(w+1)) = z := by
  have eq : ((2^w:ℕ):ℤ) = 2^w := by norm_cast
  apply Int.bmod_eq_of_le <;> rw [pow_succ,Int.natCast_mul] <;> norm_num <;> omega

theorem bound (x : ZExpr) : (value σ x).natAbs ≤ 2^x.bits := by
  have a := BitVec.toInt_lt (x:=x.term.eval σ)
  have b := BitVec.le_toInt (x.term.eval σ)
  have eq : ((2^x.bits:ℕ):ℤ) = 2^x.bits := by norm_cast
  simp only [Nat.add_sub_cancel] at a b
  unfold value
  omega

theorem lit_ok (z : ℤ) : value σ (lit z) = z := by
  simp only [lit,value,BVExpr.eval,BitVec.toInt_ofInt]
  exact noWrap (Nat.size_le.mp le_rfl)

variable (x y : ZExpr)
def together (f : ∀ {n}, BVExpr n → BVExpr n → BVExpr n) : ZExpr :=
  let k := max x.bits y.bits+2
  ⟨k,f (extend x.term (by dsimp [k];omega)) (extend y.term (by dsimp [k];omega))⟩

def plus := together x y (fun a b => .bin a .add b)
def minus := together x y sub
def quot := together x y sdiv
def prod : ZExpr :=
  let k := x.bits+y.bits+1
  ⟨k,.bin (extend x.term (by dsimp [k];omega)) .mul (extend y.term (by dsimp [k];omega))⟩

theorem joint :
    (value σ x).natAbs + (value σ y).natAbs < 2^(max x.bits y.bits+2) := by
  have a := (bound σ x).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ y.bits))
  have b := (bound σ y).trans (Nat.pow_le_pow_right (by decide) (le_max_right x.bits _))
  have c := Nat.two_pow_pos (max x.bits y.bits)
  rw [pow_add]
  omega

theorem plus_ok : value σ (plus x y) = value σ x + value σ y := by
  simp only [plus,together,value,BVExpr.eval,BVBinOp.eval,BitVec.toInt_add,extend_ok]
  exact noWrap ((Int.natAbs_add_le _ _).trans_lt (joint σ x y))

theorem minus_ok : value σ (minus x y) = value σ x - value σ y := by
  simp only [minus,together,value,sub_ok,BitVec.toInt_sub,extend_ok]
  exact noWrap ((Int.natAbs_sub_le _ _).trans_lt (joint σ x y))

theorem quot_ok : value σ (quot x y) = (value σ x).tdiv (value σ y) := by
  simp only [quot,together,value,sdiv_ok,BitVec.toInt_sdiv,extend_ok]
  have h := joint σ x y
  exact noWrap ((Int.natAbs_tdiv_le_natAbs _ _).trans_lt
    ((Nat.le_add_right (value σ x).natAbs _).trans_lt h))

theorem prod_ok : value σ (prod x y) = value σ x * value σ y := by
  simp only [prod,value,BVExpr.eval,BVBinOp.eval,BitVec.toInt_mul,extend_ok]
  apply noWrap
  rw [Int.natAbs_mul,pow_succ,pow_add]
  exact (Nat.mul_le_mul (bound σ x) (bound σ y)).trans_lt
    (by have := Nat.two_pow_pos x.bits;have := Nat.two_pow_pos y.bits; nlinarith)

end ZExpr

end
end ExpLUTSaved.KeyNet.Fast.Emit
