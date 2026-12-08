import PE.RingBTVW.LayerKeyClock

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Tape Family
attribute [local irreducible] PolyCost LeadingDegree
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem key_states (S : ℕ) (hS : 0 < S) :
    PolyCost (fun n => (publicKeyMachine S hS n).states) 17 := by
  have converter : PolyCost (fun n => (KeyFront.fromPredicate S n).flat.size) 2 := by
    apply Tape.Prog.polySize_of_pcount _ (fun n => (KeyFront.fromPredicate_count S n).1)
    simp only [(KeyFront.fromPredicate_count ..).2]
    exact Decryption.instruction_degree S
  have prep : PolyCost (fun n => (prepareKey S n).size) 2 :=
    (PolyCost.const _).add converter
  have body := (PublicMatrixCost.matrix_size S).add ((sample_size S hS).add (PolyCost.const keyFinish.size))
  simp only [publicKeyMachine,XProg.states_toMachineT,XProg.card_state]
  exact ((PolyCost.const keyFields.size).add (prep.add body)).add (PolyCost.const 4)

/-- KeyGen's n invocations plus its single compiled transition table. -/
theorem key_charged_upper (S : ℕ) (hS : 0 < S) :
    LeadingDegree (fun n => n*(publicKeyMachine S hS n).time + (publicKeyMachine S hS n).descLen) 49 := by
  let M := publicKeyMachine S hS
  have states := key_states S hS
  have entry : PolyCost (fun n => Machine.entryBits 257 (M n).states 0) 1 := by
    simpa [Machine.entryBits] using (PolyCost.const (4+4*257)).add states.bitLength
  have table : PolyCost (fun n => (M n).descLen) 18 := by
    apply (((PolyCost.const (6*3^257)).mul states).mul entry).mono
    intro n
    have tapes : (M n).tapes = 257 := rfl
    simp only [Machine.descLen,tapes,pow_zero,mul_one]
    rw [mul_right_comm 6 _ (3^257)]
  exact ((LeadingDegree.of_polyCost PolyCost.index).mul (key_clock_upper S hS)).add
    (LeadingDegree.of_polyCost table)

end AdvancedEncryption.RingBTVW.LayerProgram
