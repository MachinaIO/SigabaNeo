import SigabaNeoStd.GPU.PTX.Block.Quotient
import SigabaNeoStd.GPU.PTX.Block.Predicates

/-! # Exact tests, divisions and remainders after integer promotion -/

namespace PtxSym.Block.Scalar.IntOp

open Lachesis

def short (x : ℕ) := bit (Cmp.eq.on 64 true (highWord x) 0)
def eq32 (x y : ℕ) := taken (bit (Cmp.eq.on 32 true x y))
def remU (w x y : ℕ) := AluOp.apply (.rem w false) [x,y]
def div32 (x y : ℕ) := extend (quot 32 (narrow x) (narrow y))
def rem32 (x y : ℕ) := extend (remU 32 (narrow x) (narrow y))

variable {x y w : ℕ}

theorem eq32_iff (hx : x < 2^32) (hy : y < 2^32) : eq32 x y = decide (x = y) := by
  rw [eq32,taken_bit,Bool.eq_iff_iff,signed32 hx hy,decide_eq_true_eq]

theorem remU_eq (hx : x < 2^w) (hy : y < 2^w) : remU w x y = x%y := by
  simp only [remU,AluOp.apply,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem div32_eq (hx : x < 2^32) (hy : y < 2^32) : div32 x y = x/y := by
  rw [div32,narrow_eq hx,narrow_eq hy,quot_eq hx hy,extend_eq ((Nat.div_le_self x y).trans_lt hx)]

theorem rem32_eq (hx : x < 2^32) (hy : y < 2^32) : rem32 x y = x%y := by
  rw [rem32,narrow_eq hx,narrow_eq hy,remU_eq hx hy,extend_eq ((Nat.mod_le x y).trans_lt hx)]

theorem exact_div32 (x : ℕ) (hp : 0 < y) (h : y < 2^32) :
    Exact (.div 32 false) 2 [x,narrow y] := by
  rw [narrow_eq h]
  exact exact_div _ _ hp h

theorem exact_rem32 (x : ℕ) (hp : 0 < y) (h : y < 2^32) :
    Exact (.rem 32 false) 2 [x,narrow y] := by
  rw [narrow_eq h]
  exact exact_rem _ _ hp h

theorem lower32 (hx : x < 2^32) :
    AluOp.apply (.and 64) [x,4294967295] = x := by
  change (x &&& (2^32 - 1))%2^64 = x
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (by omega)]

end PtxSym.Block.Scalar.IntOp
