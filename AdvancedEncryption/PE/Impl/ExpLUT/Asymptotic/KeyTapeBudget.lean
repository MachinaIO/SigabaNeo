import PE.Impl.ExpLUT.Asymptotic.KeyStates
import PE.Impl.ExpLUT.Asymptotic.KeyPrepareCost

/-! Polynomial register budgets for the guarded family, including arbitrary input tape lengths. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.KeyEval
open Cslib SigabaNeo SigabaNeo.Lattices SigabaNeo.Encode SigabaNeo.Tape
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable def weight (D : Dims) := ((evalInitOps D).map (fun op ↦ op.2.weightBound)).sum
noncomputable def budget (D : Dims) (external : ℕ) :=
  external + D.N + D.K + D.N*D.K + 4*D.K*(D.N*D.K) + 4*D.K + 2^22 +
    codecSize (mpkEnc D) + codecSize (matE D (Wb D) (Fin D.K)) + codecSize (keyEnc D) + weight D

theorem budget_capacity (n x : ℕ) : Capacity (budget (dims n) x) (dims n).N (dims n).K := by
  have hK : 65536 ≤ (dims n).K := by change 65536 ≤ 65536*(n+1); omega
  have hN := (dims n).N_pos
  have hh : 1*(dims n).K ≤ (dims n).N*(dims n).K := Nat.mul_le_mul_right _ hN
  constructor <;> simp only [budget, Nat.one_mul] at * <;> omega

theorem budget_bounds (D : Dims) (x : ℕ) :
    x ≤ budget D x ∧ codecSize (mpkEnc D) ≤ budget D x ∧
    codecSize (matE D (Wb D) (Fin D.K)) ≤ budget D x ∧ codecSize (keyEnc D) ≤ budget D x ∧
    weight D ≤ budget D x := by unfold budget; omega

theorem polynomial_budget {x : ℕ → ℕ} (hx : PolynomiallyBounded x) :
    PolynomiallyBounded (fun n => budget (dims n) (x n)) := by
  have hN := polynomial_degree
  have hK := polynomial_modulusBits
  have hm := polynomial_columns
  have hb (n) : (dims n).b = 22 := rfl
  have hw (n) : (setting (dims n)).E.W = 2^22 := rfl
  simp only [budget, weight, evalInitWeight_eq, gD, gGen, hw, hb,
    fun D => (keyCodec_lengths D).1, fun D => (keyCodec_lengths D).2,
    keyCodecSize_eq, KColt, KCol, Wb, Jh, BCol, Col, len_sum, Enum.length_prod, len_fin]
  key_poly

theorem polynomial_prepareClock {M : ℕ → ℕ} (hm : PolynomiallyBounded M) :
    PolynomiallyBounded (fun n => prepareClock (M n) (dims n).N (dims n).K) := by
  have hN := polynomial_degree
  have hK := polynomial_modulusBits
  simp only [prepareClock, readyClock, clock, stepClock, bodyClock,
    KeyTight.tChainT, KeyTight.tChBodyT, KeyTight.tChainAutT, KeyTight.tAutT, KeyTight.tAMT,
    KeyTight.tABT, KeyTight.tInvT, KeyTight.tGT, KeyTight.tMatT, KeyTight.tRowT, KeyTight.tColT,
    KeyTight.tInnerT, KeyTight.tDigitT, KeyTight.tDigBT, KeyTight.tDropT, KeyTight.tMvT,
    matrixAddBodyTime, chainTime, chainBodyTime, appendAllowance, chainAutTime,
    automorphismTime, inverseMatrixTime, inverseColumnTime, inversePrefixTime, automorphismStepTime,
    automorphismMatrixTime, automorphismBodyTime, chainPreTime, coefficientClock, valueCoefficientTime,
    alphaCoefficientTime, alphaEntryTime, bitBodyTime, prefixClock, matrixTime,
    matrixOutTime, transposeTime, transposeBodyTime, rowTime, columnTime,
    innerTime, digitTime, digitBodyTime, evalInstructionTime, operationBound,
    rowPrefixTime, moveAllowance, inputClock]
  key_poly

end AdvancedEncryption.ExpLUT.Asymptotic.KeyEval
