import PE.ExpLUT.Impl.LogHalf
import PE.ExpLUT.RunBlockSteps

/-! ### The scalar units of the block transform -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Dim

/-- The two scalar units of the block convolution. -/
noncomputable def logUnits : Units := ⟨⟨LogMul, LogMul.tm⟩, ⟨WordHalf, WordHalf.tm⟩⟩

theorem dims_K_pos (D : Dims) : 0 < D.K := by
  have := D.one_lt_q
  rcases Nat.eq_zero_or_pos D.K with h | h
  · simp [Dims.q, h] at this
  · exact h

/-- `LogMul` computes `calcAt D .mul` on canonical words with a short first operand. -/
theorem logMul_meaning (D : Dims) (x y : ZMod D.q) (hx : zabs x ≤ D.K) :
    LogMul.meaning [D.K] [[x.val], [y.val]] [] = [[(calcAt D .mul x y).val]] := by
  change [[LogHalf.mulValue D.K x.val y.val]] = [[(x * y).val]]
  rw [LogHalf.mul_eq (dims_K_pos D) x y hx]

/-- `WordHalf` computes `calcAt D .half` on canonical words. -/
theorem wordHalf_meaning (D : Dims) (x y : ZMod D.q) :
    WordHalf.meaning [D.K] [[x.val], [y.val]] [] = [[(calcAt D .half x y).val]] := by
  change [[LogHalf.half D.K x.val]] = [[((2 : ZMod D.q) ^ (D.K - 1) * x).val]]
  rw [LogHalf.half_eq (dims_K_pos D) x]

theorem logUnits_mul (D : Dims) (x y : ZMod D.q) (hx : zabs x ≤ D.K) :
    (op logUnits .mul).component.meaning [D.K] [[x.val], [y.val]] [] = [[(calcAt D .mul x y).val]] :=
  logMul_meaning D x y hx

theorem logUnits_half (D : Dims) (x y : ZMod D.q) :
    (op logUnits .half).component.meaning [D.K] [[x.val], [y.val]] [] =
      [[(calcAt D .half x y).val]] :=
  wordHalf_meaning D x y

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
