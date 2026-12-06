import PE.Impl.ExpLUT.Asymptotic.KeyProposalCost

/-! Polynomial running time of the complete honest candidate attempt and packed output. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.Candidate
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

@[fun_prop] theorem polynomial_proposalClock {M I : ℕ → ℕ}
    (hm : PolynomiallyBounded M) (hi : PolynomiallyBounded I) :
    PolynomiallyBounded (fun n => proposalClock (dims n) (M n) (I n)) := by
  have hn := polynomial_degree
  have hpi := polynomial_nPI
  have hk := polynomial_modulusBits
  have hw n : (setting (dims n)).E.W = 2^22 := rfl
  have fixed n : (dims n).b = 22 := rfl
  have hsrc : PolynomiallyBounded (fun n => bhPrefixLength (dims n)) := by
    simp only [bhPrefixLength,fun D => (public_input_lengths D).1,fixed]
    exp_poly
  have hrows : PolynomiallyBounded (fun n => (bhIndices (dims n)).length) := by
    simp only [bhIndices_length,fun D => (public_input_lengths D).2.1,fixed]
    exp_poly
  have hhelpers : PolynomiallyBounded (fun n => (Enum.list (α := Jh (dims n))).length) := by
    simp_rw [fun D => (public_input_lengths D).2.2.2.2]
    exact PolynomiallyBounded.const (22*2)
  have hmpk : PolynomiallyBounded (fun n => mpkDOffset (dims n)) :=
    .mono_of_le (KeyEval.polynomial_budget (PolynomiallyBounded.const 0)) fun n =>
      (Nat.sub_le (codecSize (mpkEnc (dims n))) _).trans (KeyEval.budget_bounds _ 0).2.1
  simp only [proposalClock, digitClock, pubStepTime, rowClock, positiveTime, negTime, corrTime,
    KeyTight.tStepT, KeyTight.tCoordT, KeyTight.tInlT, KeyTight.tAutDotT,
    RedKeyT.autGT, RedKeyT.sdT, RedKeyT.autQT, RedKeyT.autBT, RedKeyT.ipT, RedKeyT.ipBT, RedKeyT.mvT, assembleTime, digitsTailTime, targetTime, targetHeadTime,
    targetTailLength, decomposeRowsTime, decomposeRowTime, digitQueueTime, digitQueueBodyTime,
    autDotTime, signedProductTime, innerProductTime, innerProductBodyTime, evalInstructionTime,
    autGatheredTime, autQueueTime, autQueueBodyTime, negativeCoeffTime, powersTime, powersBodyTime,
    ringOneTime, repeatAppendTime, appendAFTime, prefixTime, gatherTime, gatherStepTime, fetchTime,
    appendAllowance, moveAllowance, operationBound, hw]
  key_poly

@[fun_prop] theorem polynomial_digitClock {M I : ℕ → ℕ} (hm : PolynomiallyBounded M)
    (hi : PolynomiallyBounded I) : PolynomiallyBounded (fun n => digitClock (dims n) (M n) (I n)) :=
  .mono_of_le (polynomial_proposalClock hm hi) fun _ => by dsimp only [proposalClock]; omega

theorem honestAt (D : Dims) (B r x : ℕ) (b : Fin 64 → ℕ)
    (h : RingInputs x D.N D.K (layout x D.N D.K b)) (hb : b rB1 = 1) (hz : b rZ ≤ D.N*D.K)
    (hB : B ≤ D.K) :
    let M := room D x
    ∃ c, Cert (MVM.compile (tryKeyC D B r)) (layout x D.N D.K b) (layout M D.N D.K c)
      (proposalClock D M (tableBound D) + acceptClock D B M) ∧ RingInputs M D.N D.K (layout M D.N D.K c) := by
  let M := room D x
  have ctx := room_spec D x
  have le : x ≤ M := by dsimp only [M,room]; omega
  have h' := layout_lift_inputs _ _ _ _ b le h
  obtain ⟨c,p,hc,hbit,hzero⟩ := proposal ctx b h' hb hz
  have h1 : 1 ≤ M := by dsimp only [M,room]; omega
  have hsize : codecSize (keyEnc D) ≤ M := (Nat.mul_le_mul_right _ ctx.sizes.output).trans ctx.offsets
  obtain ⟨a,ha⟩ := accept D B r M c hc hbit hzero h1 hB (ctx.sizes.candidate.trans ctx.indices) hsize
  exact ⟨_,(p.seq a).mono (layout_lift _ _ _ _ b le) le_rfl le_rfl,ha⟩

theorem honestAttempt : AttemptBound (fun n => tryKeyC (dims n) (boxBits n) (acceptRadius n)) := by
  intro x hx
  let M n := room (dims n) (x n)
  have hm : PolynomiallyBounded M := polynomial_room hx
  refine ⟨fun n => proposalClock (dims n) (M n) (tableBound (dims n)) + acceptClock (dims n) (boxBits n) (M n), M,
    (polynomial_proposalClock hm table_poly).add (polynomial_acceptClock hm),hm,?_⟩
  intro n b h hb hz
  exact honestAt _ _ _ _ b h hb hz (key_bounds n).2.1

/-- The suffix begins at the register image returned by keyPrepareC and ends on the output tape. -/
theorem polynomial_candidateSuffix (M : ℕ → ℕ) (hm : PolynomiallyBounded M) :
    ∃ T L : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded L ∧ ∀ n a,
      RingInputs (M n) (dims n).N (dims n).K a →
      Cert (suffix (fun j => tryKeyC (dims j) (boxBits j) (acceptRadius j)) n)
        a (outputBounds (L n)) (T n) :=
  polynomial_suffix honestAttempt M hm

end AdvancedEncryption.ExpLUT.Asymptotic.Candidate
