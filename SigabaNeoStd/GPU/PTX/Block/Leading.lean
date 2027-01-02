import SigabaNeoStd.GPU.PTX.Block.Conditions

/-! # Finding the most significant bit of a nonzero word -/

namespace PtxSym.Block.Scalar.IntOp
open Lachesis

variable {w x : ℕ}

theorem topBit (pos : 0 < x) (lt : x < 2^w) : msb? w x = some x.log2 := by
  induction w with
  | zero => simp at lt; omega
  | succ w ih =>
    rw [msb?,List.range_succ,List.reverse_append]
    change List.find? x.testBit (w::(List.range w).reverse) = _
    rw [List.find?_cons]
    by_cases h : x < 2^w
    · rw [Nat.testBit_lt_two_pow h]
      exact ih h
    · have e : x.log2 = w := by
        have := (Nat.log2_lt pos.ne').mpr lt
        have := mt (Nat.log2_lt (k:=w) pos.ne').mp h
        omega
      rw [← e,Nat.testBit_log2 pos.ne']

theorem leading (pos : 0 < x) (lt : x < 2^w) :
    AluOp.apply (.clz w) [x] = w-1-x.log2 := by
  simp only [AluOp.apply,topBit pos lt,Option.map_some,Option.getD_some]

theorem gtU_eq {y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    AluOp.apply (.setp .gt w false) [x,y] = bit (decide (y < x)) := by
  simp only [AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Int.ofNat_lt,bit]

end PtxSym.Block.Scalar.IntOp
