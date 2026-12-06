import PE.Impl.ExpLUT.Asymptotic.EncRoundCertificates
import PE.Impl.ExpLUT.Asymptotic.EncBlockSweep

/-! The twenty-two literal rounds charge the symbolic block at its initialized counters. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open SigabaNeo.Tape.Prog.SpecT
open AdvancedEncryption.ExpLUT.Prog.EncTight AdvancedEncryption.ExpLUT.Prog.EncW

def literalOverhead (M : ℕ) := 2 * ((2^22+1)*(2*(M+(2^22+1))+5)) + 2*(2*M+3)

noncomputable def blockClock {k} (p : Tape.Prog k) (σ : Asg) (M n : ℕ) :=
  (2*M+3)*pEval (inputs M n) (work p σ) + literalOverhead M

attribute [local irreducible] PolyCost in
theorem rounds_degree {k} {p : Tape.Prog k} {σ : Asg}
    (hs : pDegree [6,2,1,2,0,3] (work p σ) ≤ 12) {m : ℕ → ℕ} (hm : PolyCost m 6) :
    PolyCost (fun n => 22*blockClock p σ (m n) n+(2*m n+3)) 18 := by
  have sweep := ((input_degrees hm).polyCost _).weaken hs
  have atom := ((PolyCost.const 2).mul hm).add (.const 3)
  have literal := ((PolyCost.const 2).mul ((PolyCost.const (2^22+1)).mul
    (((PolyCost.const 2).mul (hm.add (.const (2^22+1)))).add (.const 5)))).add ((PolyCost.const 2).mul atom)
  exact ((PolyCost.const 22).mul ((atom.mul sweep).add literal)).add atom

private theorem top_inputs (M n : ℕ) : top (inputs M n) = M := rfl

private theorem slots_le {k} (σ : Asg) (a b j : Fin k) (ρ : List ℕ) (ha : j ≠ a) (hb : j ≠ b) :
    bnd ρ (openSlots σ a.val b.val) j ≤ bnd ρ σ j := by
  unfold openSlots
  rw [bnd_aSet_apply,bnd_aSet_apply,if_neg hb,if_neg ha]

set_option maxRecDepth 32000
set_option maxHeartbeats 600000

private theorem helperRound (n M j : ℕ) (hM : 2^22 ≤ M) (hj : j ≤ 22) (τ : Asg)
    (ht : ∀ i : Fin 69, i ≠ 5 → i ≠ 6 → bnd (inputs M n) τ i ≤ bnd (inputs M n) σHE i) :
    TB (helperRoundP (dims n) j) (inputs M n) τ σHE (blockClock hBlkP σHE M n) := by
  have wa : (List.replicate (2^j) false).length ≤ 2^22 := by
    simp only [List.length_replicate]; exact Nat.pow_le_pow_right (by decide) hj
  have wb : (List.replicate (2^(dims n).b-2^j) false).length ≤ 2^22 := by
    simp only [List.length_replicate]; exact Nat.sub_le (2^22) _
  have boundA : bnd (inputs M n) σHE (5 : Fin 69) = 2^22 := by
    simp [inputs,bnd,σHE,pn,mo,pEval,mEval,aGet,show (dims n).b = 22 from rfl]
  have boundB : bnd (inputs M n) σHE (6 : Fin 69) = 2^22 := by
    simp [inputs,bnd,σHE,pn,mo,pEval,mEval,aGet,show (dims n).b = 22 from rfl]
  have run := round_from (W := 2^22) (τ := τ) (block_layout helperRestores (inputs M n))
    (5 : Fin 69) 6 _ _ ht (wa.trans_eq boundA.symm) (wb.trans_eq boundB.symm) wa wb hM
  simpa only [helperRoundP,blockClock,literalOverhead,top_inputs,Nat.add_assoc] using run

theorem helperRounds (n M : ℕ) (hM : 2^22 ≤ M) (j r : ℕ) (hj : j+r ≤ 22) :
    TB (helperPairsP (dims n) j r) (inputs M n) σHE σHE
      (r*blockClock hBlkP σHE M n + (2*M+3)) := by
  induction r generalizing j with
  | zero => simpa only [Nat.zero_mul,Nat.zero_add,helperPairsP,top_inputs] using
      TB.cpSelf (0 : Fin 69) (inputs M n) σHE
  | succ r ih =>
    have first := helperRound n M j hM (by omega) σHE (fun _ _ _ => le_rfl)
    have h := first.seq (ih (j+1) (by omega))
    simpa only [helperPairsP,Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

theorem helperInitialized (n M : ℕ) (hM : 2^22 ≤ M) :
    TB (helperPairsP (dims n) 0 22) (inputs M n) (openSlots σHE 5 6) σHE
      (22*blockClock hBlkP σHE M n + (2*M+3)) := by
  have first := helperRound n M 0 hM (by decide) (openSlots σHE 5 6)
    (fun i => slots_le σHE (5 : Fin 69) 6 i (inputs M n))
  have h := first.seq (helperRounds n M hM 1 21 (by decide))
  change TB _ _ _ _ ((21+1)*blockClock hBlkP σHE M n + (2*M+3))
  rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_left_comm]
  exact h

private theorem autRound (n M j : ℕ) (hM : 2^22 ≤ M) (hj : j ≤ 22) (τ : Asg)
    (ht : ∀ i : Fin 85, i ≠ 7 → i ≠ 8 → bnd (inputs M n) τ i ≤ bnd (inputs M n) σAE i) :
    TB (autRoundP (dims n) j) (inputs M n) τ σAE (blockClock autBlkP σAE M n) := by
  have wa : (List.replicate (2^j) false).length ≤ 2^22 := by
    simp only [List.length_replicate]; exact Nat.pow_le_pow_right (by decide) hj
  have wb : (List.replicate (2^(dims n).b-2^j) false).length ≤ 2^22 := by
    simp only [List.length_replicate]; exact Nat.sub_le (2^22) _
  have boundA : bnd (inputs M n) σAE (7 : Fin 85) = 2^22 := by
    simp [inputs,bnd,σAE,pn,mo,pEval,mEval,aGet,show (dims n).b = 22 from rfl]
  have boundB : bnd (inputs M n) σAE (8 : Fin 85) = 2^22 := by
    simp [inputs,bnd,σAE,pn,mo,pEval,mEval,aGet,show (dims n).b = 22 from rfl]
  have run := round_from (W := 2^22) (τ := τ) (block_layout autRestores (inputs M n))
    (7 : Fin 85) 8 _ _ ht (wa.trans_eq boundA.symm) (wb.trans_eq boundB.symm) wa wb hM
  simpa only [autRoundP,blockClock,literalOverhead,top_inputs,Nat.add_assoc] using run

theorem autRounds (n M : ℕ) (hM : 2^22 ≤ M) (j r : ℕ) (hj : j+r ≤ 22) :
    TB (autBlocksP (dims n) j r) (inputs M n) σAE σAE
      (r*blockClock autBlkP σAE M n + (2*M+3)) := by
  induction r generalizing j with
  | zero => simpa only [Nat.zero_mul,Nat.zero_add,autBlocksP,top_inputs] using
      TB.cpSelf (0 : Fin 85) (inputs M n) σAE
  | succ r ih =>
    have first := autRound n M j hM (by omega) σAE (fun _ _ _ => le_rfl)
    have h := first.seq (ih (j+1) (by omega))
    simpa only [autBlocksP,Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

theorem autInitialized (n M : ℕ) (hM : 2^22 ≤ M) :
    TB (autBlocksP (dims n) 0 22) (inputs M n) (openSlots σAE 7 8) σAE
      (22*blockClock autBlkP σAE M n + (2*M+3)) := by
  have first := autRound n M 0 hM (by decide) (openSlots σAE 7 8)
    (fun i => slots_le σAE (7 : Fin 85) 8 i (inputs M n))
  have h := first.seq (autRounds n M hM 1 21 (by decide))
  change TB _ _ _ _ ((21+1)*blockClock autBlkP σAE M n + (2*M+3))
  rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_left_comm]
  exact h

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
