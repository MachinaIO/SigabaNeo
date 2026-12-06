import PE.Impl.ExpLUT.Prog.KeyTimeEvalReady
import PE.Impl.ExpLUT.Prog.KeyTightChain

/-! A tape-length invariant and clock for the public lookup evaluator across ring dimensions. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.KeyEval
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime

structure Caps (N K : ℕ) (b : Fin 64 → ℕ) where
  chain : ChainCaps N K b
  coefficient : CoefficientCaps N K 14 (2 ^ 22) b
  alpha : b rAl ≤ N * K
  digitIndex : b rTK1 ≤ K
  digits : b rTK ≤ K
  inner : b rCi ≤ 4 * K
  columns : b rCj ≤ 2 * K
  exponent : b rP = 2 ^ 22
  chainBits : b rCt ≤ 22
  powers : 2 ^ 22 ≤ b rPw2
  rowTemplate : b rTKNK ≤ K * (N * K)
  gadgetRow : K * (N * K) ≤ b rRo0
  gadgetMatrix : 2 * (K * (N * K)) + 2 * b rTKNK ≤ b rMA
  addCount : b rT4K ≤ 4 * K
  addCounter : b rT4K ≤ b rCi
  accumulator : (4 * K) * (N * K) ≤ b rAccL
  accumulatorStream : b rAccL ≤ b rRo0
  outputStream : b rMOut ≤ b rRo1
  baseMatrix : b rB ≤ b rMA
  gadgetCopy : b rMA ≤ b rGX
  mu : N * K ≤ b rMu
  index : N * K ≤ b rJ
  inputMatrix : b rA ≤ b rMA
  inputStream : b rAinS = b rMAd
  outputMatrix : b rMOut ≤ b rB
  accumulatorTemplate : b rT4KNK ≤ b rAccL
  zeroIndex : b rZ ≤ b rJ
  initialMu : b rMu0 ≤ b rMu
  tableCopy : b rTW ≤ b rCj2
  tableCount : b rCj2 ≤ 2 ^ 22
  result : b rAccL ≤ b rA
  stepsCopy : b rT15 ≤ b rCst
  steps : b rCst ≤ 15

def envelope (M N K : ℕ) (r : Fin 64) : ℕ :=
  if r = rX0 ∨ r = rX1 ∨ r = rAc0 ∨ r = rAc1 ∨ r = rDA ∨ r = rZ ∨ r = rAl ∨ r = rOne then
    N * K
  else if r = rTK ∨ r = rTK1 then K
  else if r = rCi ∨ r = rT4K then 4 * K
  else if r = rCj ∨ r = rT2K then 2 * K
  else if r = rP ∨ r = rPw2 ∨ r = rTW ∨ r = rCj2 then 2 ^ 22
  else if r = rCt ∨ r = rTb then 22
  else if r = rTe then 14
  else if r = rCst ∨ r = rT15 then 15
  else if r = rBit1 then 1
  else if r = rTKNK then K * (N * K)
  else M


def coefficientClock (M N K : ℕ) :=
  2*M+5 + alphaCoefficientTime M N K 14 (2^22) + valueCoefficientTime M N K (2^22)

def bodyClock (M N K : ℕ) :=
  coefficientClock M N K + 2*(2*M+5) + KeyTight.tChainT M N K K M K (4*K) (2*K) (2^22) 22 +
  (4*(2*M+5) + K*(2*M+(appendAllowance M+evalInstructionTime M N K)+4)+2+3*appendAllowance M) +
  KeyTight.tInvT M N K K K (2*K) +
  (4*(2*M+5)+(4*K)*(2*M+matrixAddBodyTime M N K+4)+2) + 2*operationBound M N K M

def prefixClock (M N K : ℕ) := 8*(2*M+5) + KeyTight.tMatT M N K K K (4*K) (2*K)
def stepClock (M N K : ℕ) := prefixClock M N K + (2^22)*(2*M+bodyClock M N K+4)+2+
  (2*M+5)+moveAllowance M
def clock (M N K : ℕ) := (2*M+5)+15*(2*M+stepClock M N K+4)+2+stepClock M N K
theorem compile_jBodyK_family (M N K : ℕ) (cf : Code) (b : Fin 64 → ℕ)
    (h : RingInputs M N K (layout M N K b))
    (hc : Caps N K b) (hw : 2^22 ≤ M) (hs : 4*K*(N*K) ≤ M)
    (hf : Cert (MVM.compile cf) (layout M N K b)
      (layout M N K b) (coefficientClock M N K)) :
    Cert (MVM.compile (jBodyK cf)) (layout M N K b)
      (layout M N K b) (bodyClock M N K) := by
  have p0 := layout_copy M N K b h.top rMA rB hc.baseMatrix
  have p1 := (KeyTight.tChainC M N K K M K (4*K) (2*K) (2^22) 22 b h hc.chain hc.digits hc.inner hc.columns
    hc.exponent.le hc.chainBits hw hc.exponent.ge hc.digitIndex (by simpa using h.top (tR rKc))).mono le_rfl
      (layout_mono _ _ _ (cap_update_le b rPw2 _ hc.powers)) le_rfl
  have p2 := layout_copy M N K b h.top rGX rMA hc.gadgetCopy
  have p3 := (compile_agC_exact M N K K b h hc.alpha hc.digits (by
    have hr := hc.rowTemplate
    have hs' : 4*(K*(N*K)) ≤ M := by simpa [Nat.mul_assoc] using hs
    omega)).mono le_rfl
    (layout_mono _ _ _ (gadgetResult_le _ _ _ b hc.chain.x0.ge hc.chain.rows
      hc.gadgetRow hc.gadgetMatrix)) le_rfl
  have p4 := KeyTight.tGinvMulC M N K K K (2*K) b h hc.chain.toMatrixCaps hc.digits hc.columns hc.chain.inverse hc.digitIndex
  have p5 := (compile_matAddC_exact M N K (4*K) b h hc.chain.zero hc.addCount hs).mono le_rfl
    (layout_mono _ _ _ (matrixAddResult_le _ _ _ b hc.chain.x0.ge hc.chain.x1.ge
      hc.accumulatorStream hc.outputStream hc.addCounter hc.accumulator)) le_rfl
  have p6 := layout_op M N K b h .aut rMu rMu rKc hc.mu
  have p7 := layout_op M N K b h .add rJ rJ rOne hc.index
  rw [jBodyK]
  exact (hf.seq (p0.seq (p1.seq (p2.seq (p3.seq (p4.seq (p5.seq (p6.seq p7)))))))).mono
    le_rfl le_rfl (by first | unfold bodyClock; omega | unfold prefixClock; omega | unfold clock; omega)

theorem compile_stepPre_family (M N K : ℕ) (b : Fin 64 → ℕ)
    (h : RingInputs M N K (layout M N K b))
    (hc : Caps N K b) :
    Cert (MVM.compile stepPre) (layout M N K b)
      (layout M N K b) (prefixClock M N K) := by
  have p0 := layout_copy M N K b h.top rMA rA hc.inputMatrix
  have p1 := layout_copy M N K b h.top rMAd rAinS hc.inputStream.le
  have p2 := KeyTight.tMulPKC M N K K K (4*K) (2*K) b h hc.chain.toMatrixCaps hc.digits hc.inner hc.columns hc.digitIndex
  have p3 := layout_copy M N K b h.top rAinS rMAd hc.inputStream.ge
  have p4 := layout_copy M N K b h.top rB rMOut hc.outputMatrix
  have p5 := layout_copy M N K b h.top rAccL rT4KNK hc.accumulatorTemplate
  have p6 := layout_copy M N K b h.top rJ rZ hc.zeroIndex
  have p7 := layout_copy M N K b h.top rMu rMu0 hc.initialMu
  have p8 := layout_copy M N K b h.top rCj2 rTW hc.tableCopy
  rw [stepPre]
  exact (p0.seq (p1.seq (p2.seq (p3.seq (p4.seq (p5.seq (p6.seq (p7.seq p8)))))))).mono
    le_rfl le_rfl (by first | unfold bodyClock; omega | unfold prefixClock; omega | unfold clock; omega)

theorem compile_stepK_family (M N K : ℕ) (cf : Code) (b : Fin 64 → ℕ)
    (h : RingInputs M N K (layout M N K b))
    (hc : Caps N K b) (hw : 2^22 ≤ M) (hs : 4*K*(N*K) ≤ M)
    (hf : Cert (MVM.compile cf) (layout M N K b)
      (layout M N K b) (coefficientClock M N K)) :
    Cert (MVM.compile (stepK cf)) (layout M N K b)
      (layout M N K b) (stepClock M N K) := by
  have p0 := compile_stepPre_family M N K b h hc
  have hb := compile_jBodyK_family M N K cf b h hc hw hs hf
  have p1 := rep_fixed rCj2 (jBodyK cf) (layout M N K b)
    M (2 ^ 22) (bodyClock M N K) h.top (by simpa using hc.tableCount) hb
  have p2 := layout_copy M N K b h.top rA rAccL hc.result
  have p3 := layout_drop M N K b h rCs rTtab (by decide)
  rw [stepK]
  exact (p0.seq (p1.seq (p2.seq p3))).mono le_rfl le_rfl (by unfold stepClock; omega)

/-- The actual fifteen alpha steps and final value step, with their real coefficient routines. -/
theorem compile_evalC_family (M N K : ℕ) (b : Fin 64 → ℕ)
    (h : RingInputs M N K (layout M N K b))
    (hc : Caps N K b) (hw : 2^22 ≤ M) (hs : 4*K*(N*K) ≤ M) :
    Cert (MVM.compile evalC) (layout M N K b)
      (layout M N K b) (clock M N K) := by
  have hfa := (compile_cfA_flexible M N K 14 (2^22) b h hc.coefficient).mono le_rfl le_rfl
    (show _ ≤ coefficientClock M N K by unfold coefficientClock; omega)
  have hfv := (compile_cfV_flexible M N K 14 (2^22) b h hc.coefficient).mono le_rfl le_rfl
    (show _ ≤ coefficientClock M N K by unfold coefficientClock; omega)
  have p0 := layout_copy M N K b h.top rCst rT15 hc.stepsCopy
  have ha := compile_stepK_family M N K cfA b h hc hw hs hfa
  have p1 := rep_fixed rCst (stepK cfA) (layout M N K b)
    M 15 (stepClock M N K) h.top (by simpa using hc.steps) ha
  have p2 := compile_stepK_family M N K cfV b h hc hw hs hfv
  rw [evalC]
  exact (p0.seq (p1.seq p2)).mono le_rfl le_rfl (by first | unfold bodyClock; omega | unfold prefixClock; omega | unfold clock; omega)


structure Capacity (M N K : ℕ) : Prop where
  wordLower : 16384 ≤ N*K
  degree : N ≤ M
  width : K ≤ M
  ring : N*K ≤ M
  matrix : 4*K*(N*K) ≤ M
  rows : 4*K ≤ M
  table : 2^22 ≤ M

theorem envelope_top {M N K : ℕ} (h : Capacity M N K) (r : Fin 64) : envelope M N K r ≤ M := by
  have h1 := h.width
  have h2 := h.ring
  have h3 : 4*(K*(N*K)) ≤ M := by simpa [Nat.mul_assoc] using h.matrix
  have h4 := h.rows
  have h5 := h.table
  unfold envelope
  split_ifs <;> omega

theorem envelope_inputs {M N K : ℕ} (h : Capacity M N K) :
    RingInputs M N K (layout M N K (envelope M N K)) :=
  layout_inputs _ _ _ _ (envelope_top h) h.ring h.degree h.width

theorem envelope_caps {M N K : ℕ} (h : Capacity M N K) : Caps N K (envelope M N K) := by
  have h1 := h.width
  have h2 := h.ring
  have h3 : 4*(K*(N*K)) ≤ M := by simpa [Nat.mul_assoc] using h.matrix
  have h4 := h.rows
  have h5 := h.table
  have h6 := h.wordLower
  repeat' first | apply Caps.mk | apply ChainCaps.mk | apply MatrixCaps.mk | apply InnerCaps.mk | apply CoefficientCaps.mk
  all_goals norm_num [envelope] <;> first | assumption | omega | simpa [Nat.mul_assoc] using h.matrix

end AdvancedEncryption.ExpLUT.Asymptotic.KeyEval
