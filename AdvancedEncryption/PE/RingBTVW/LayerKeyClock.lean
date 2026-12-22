import PE.RingBTVW.LayerKeyBodyCost

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Tape SigabaNeo.Encode Family PE.BranchingProgram
attribute [local irreducible] PolyCost LeadingDegree
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

theorem keyInput_degree (S : ℕ) (hS : 0 < S) : PolyCost (keyInputBound S hS) 17 := by
  let m := parameterIndex S
  let v n := degree (m n)*modulusBits (m n)
  let tr n := (2*digits (m n))*v n + v n
  have hv := (ring_upper S).mul (width_upper S)
  have ht : PolyCost tr 8 := (((PolyCost.const 2).mul (digits_upper S)).mul hv).add hv
  have hd := Decryption.input_degree S hS
  apply (hd.add ((PolyCost.const 2).mul ht)).mono
  intro n
  let hk := digit_capacity (m n)
  let c := config (m n) (predicateBound S n)
  let h := (PE.paramsWord (Growing.univ S hS n) (linearUseParams n)).length
  let pub := Decryption.publicWidth n hk c
  change (2*h+1) + ((2*(pub + ((Enum.list (α := Fin 1)).length *
    ((Enum.list (α := Fresh.Col (digits (m n)))).length * v n) + v n))+1) + (2*predicateBound S n+1)) ≤ _
  simp only [tr,Enum.length_prod,Algo.len_fin,one_mul]
  dsimp only [Decryption.inputBound]
  dsimp only [h,pub,c,hk,m] at *
  omega

private theorem prepare_bounds (S : ℕ) (l : ℕ → Fin 257 → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    PolyCost (fun n => (prepareKey S n).timeBoundT (l n)) 19 ∧
      PolyCost (fun n => supB ((prepareKey S n).lenBoundT (l n))) 17 := by
  let copy : Tape.Prog 257 := .prim (.copy 1 (keyMatrixPorts (ValVM.tWd ValVM.GS)))
  let a n := copy.lenBoundT (l n)
  let b n := a n ∘ keyPredicatePorts
  let M n := supB (l n)
  let P := KeyFront.instructionCount S
  have hp := Decryption.instruction_degree S
  have hc n := Tape.Prog.ubp_prim0 (.copy 1 (keyMatrixPorts (ValVM.tWd ValVM.GS))) rfl
    (M n) (l n) (le_supB _)
  have ha : PolyCost (fun n => supB (a n)) 17 := space.mono fun n => Finset.sup_le fun i _ => (hc n).2 i
  have fit n i : b n i ≤ M n := (hc n).2 _
  have conv n := KeyFront.fromPredicate_clock S n (M n) (b n) (fit n)
  have inner : PolyCost (fun n => supB ((KeyFront.fromPredicate S n).lenBoundT (b n))) 17 := by
    apply (space.add hp).mono
    intro n
    apply Finset.sup_le
    intro j _
    obtain ⟨free,count⟩ := KeyFront.fromPredicate_count S n
    rw [← count]
    exact Tape.Prog.lenBoundT_le_pcount _ free _ (fit n) j
  have tc := (((PolyCost.const 2).mul (space.add (PolyCost.const 1))).add (PolyCost.const 3)).mono
    (fun n => (hc n).1)
  have tv := (hp.mul (((PolyCost.const 2).mul (space.add hp)).add (PolyCost.const 5))).mono conv
  exact ⟨tc.add tv, PublicMatrixCost.after_frame keyPredicatePorts _ a ha inner⟩

/-- The sampler's bound holds for a per-tape envelope as well as a fresh input store.
The table check can reuse the sampler's tapes and leave different static bounds on them. -/
theorem key_clock_at (S : ℕ) (hS : 0 < S) (I : ℕ → ℕ) (l : ℕ → Fin 257 → ℕ)
    (hi : PolyCost I 17) (fit : ∀ n i, l n i ≤ I n) :
    LeadingDegree (fun n => (2*I n+2) + (keySampler S n).timeBoundT (l n) +
      (2*(keySampler S n).lenBoundT (l n) (keySamplePorts 0)+2)) 41 := by
  let a n := keyFields.lenBoundT (l n)
  let b n := (prepareKey S n).lenBoundT (a n)
  let m := parameterIndex S
  let body n := keyBody S n (digit_capacity (m n)) (config (m n) (predicateBound S n)) (tryConfig (m n))
  have fields n := keyFields_bounds (I n) _ (fit n)
  have tf := ((PolyCost.const 10000).mul ((hi.add (PolyCost.const 1)).pow 2)).mono (fun n => (fields n).1)
  have sa : PolyCost (fun n => supB (a n)) 17 :=
    ((PolyCost.const 8).mul hi).mono fun n => Finset.sup_le fun i _ => (fields n).2 i
  obtain ⟨tp,sb⟩ := prepare_bounds S a sa
  obtain ⟨tb,sc⟩ := keyBody_bounds S hS b sb
  have out := sc.mono (fun n => le_supB ((body n).lenBoundT (b n)) (keySamplePorts 0))
  have entry := ((PolyCost.const 2).mul hi).add (PolyCost.const 2)
  have exitCost := ((PolyCost.const 2).mul out).add (PolyCost.const 2)
  exact ((LeadingDegree.of_polyCost entry).add ((LeadingDegree.of_polyCost tf).add
    ((LeadingDegree.of_polyCost tp).add tb))).add (LeadingDegree.of_polyCost exitCost)

/-- Upper leading degree of the compiled KeyGen clock, including harness input and output. -/
theorem key_clock_upper (S : ℕ) (hS : 0 < S) :
    LeadingDegree (fun n => (publicKeyMachine S hS n).time) 41 :=
  key_clock_at S hS (keyInputBound S hS) (fun n => Tape.Prog.inputBound 255 (keyInputBound S hS n))
    (keyInput_degree S hS) (by
      intro n i
      simp [Tape.Prog.inputBound, Function.update_apply]
      split <;> omega)

end AdvancedEncryption.RingBTVW.LayerProgram
