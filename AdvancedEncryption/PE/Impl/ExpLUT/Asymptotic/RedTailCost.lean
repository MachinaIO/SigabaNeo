import PE.Impl.ExpLUT.Asymptotic.KeyHonestAttempt
import PE.Impl.ExpLUT.Asymptotic.SimAttemptCost

/-! Polynomial clock and workspace of the sampled simulated-key suffix. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.SimCandidate
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime RedKeyT

@[fun_prop] theorem polynomial_tryClock {M I : ℕ → ℕ} (hm : PolynomiallyBounded M) (hi : PolynomiallyBounded I) :
    PolynomiallyBounded (fun n => tryClock (dims n) (boxBits n) (M n) (I n)) := by
  have hn := polynomial_degree
  have hk := polynomial_modulusBits
  have hdig := Candidate.polynomial_digitClock hm hi
  have hasm := Candidate.polynomial_assembleTime hm hi
  have hacc := Candidate.polynomial_acceptClock hm
  have hp : PolynomiallyBounded (fun n => bhPrefixLength (dims n)) :=
    .mono_of_le (table_poly.mul (hn.mul hk)) fun n => Nat.mul_le_mul_right _ (tableBounds _).source
  have w n : (setting (dims n)).E.W = 2^22 := rfl
  simp only [tryClock, corrClock, mvSubT, mvRowT, ipT, ipBT, mvT, uClock, uRowT, ringOneTime,
    decomposeRowsTime, decomposeRowTime, digitQueueTime, digitQueueBodyTime, recomposeTime,
    recomposeBodyTime, innerProductTime, innerProductBodyTime, evalInstructionTime, autQueueTime,
    autQueueBodyTime, prefixTime, gatherTime, gatherStepTime, fetchTime, appendAllowance,
    moveAllowance, operationBound,w]
  key_poly

theorem simulatedAt (D : Dims) (B r x : ℕ) (b : Fin 64 → ℕ)
    (h : RingInputs x D.N D.K (layout x D.N D.K b)) (hb : b rB1 = 1) (hz : b rZ ≤ D.N*D.K)
    (hB : B ≤ D.K) :
    let M := Candidate.room D x
    ∃ c, Cert (MVM.compile (simTryKeyC D (uC D) B r)) (layout x D.N D.K b) (layout M D.N D.K c)
      (tryClock D B M (tableBound D)) ∧ RingInputs M D.N D.K (layout M D.N D.K c) := by
  have le : x ≤ Candidate.room D x := by dsimp only [Candidate.room]; omega
  obtain ⟨c,p,hc⟩ := tryProgram (r := r) (Candidate.room_spec D x) b (layout_lift_inputs _ _ _ _ b le h) hb hz hB
    (by dsimp only [Candidate.room]; omega)
  exact ⟨c,p.mono (layout_lift _ _ _ _ b le) le_rfl le_rfl,hc⟩

theorem simulatedAttempt : Candidate.AttemptBound (fun n => simTryKeyC (dims n) (uC (dims n)) (boxBits n) (acceptRadius n)) := by
  intro x hx
  let M n := Candidate.room (dims n) (x n)
  have hm : PolynomiallyBounded M := Candidate.polynomial_room hx
  exact ⟨_,M,polynomial_tryClock hm table_poly,hm,fun n b h hb hz => simulatedAt _ _ _ _ b h hb hz (key_bounds n).2.1⟩

theorem tail (M : ℕ → ℕ) (hm : PolynomiallyBounded M) :
    ∃ T L : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded L ∧ ∀ n a,
      RingInputs (M n) (dims n).N (dims n).K a →
      Cert (rkTailP (dims n) (boxBits n) (acceptRadius n)) a (outputBounds (L n)) (T n) := by
  obtain ⟨t,l,ht,hl,p⟩ := Candidate.polynomial_suffix simulatedAttempt M hm
  exact ⟨t,l,ht,hl,fun n a h => (p n a h).seq_assoc⟩

end AdvancedEncryption.ExpLUT.Asymptotic.SimCandidate
