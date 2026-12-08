import PE.RingBTVW.LayerBggClockLower
import PE.RingBTVW.LayerRegisterDegree

namespace AdvancedEncryption.RingBTVW.LayerProgram.BggClockUpper

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym SigabaNeo.Tape.ValVM
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo Family

set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
attribute [local irreducible] LeadingDegree PolyCost

open RegisterDegree

private abbrev bank : Fin 256 ↪ Fin 796 :=
  ⟨DecLayout.bggPort,fun _ _ h => Fin.ext (by simpa [DecLayout.bggPort] using congrArg Fin.val h)⟩
private noncomputable abbrev initial (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  (BggLoaderCost.familyLoaders S n).lenBoundT (Decryption.circuitEntry S hS n)
private abbrev bs (S n : ℕ) : Fin 132 → ℕ := bnd (cipherStepEnv S n) StepT.σSt2
private abbrev operand (S n : ℕ) := bs S n 0
private abbrev bitWidth (S n : ℕ) :=
  let m := parameterIndex S n
  let N := degree m
  let K := modulusBits m
  lenA N K (K+1) 1 + lenA N K (K+1) 1 + N*K

private theorem operand_eq (S n : ℕ) : operand S n = bitWidth S n := by
  change pEval (cipherStepEnv S n) StepT.pV = _
  simp [cipherStepEnv,StepT.pV,pEval,mEval,bitWidth,lenA,digits]; ring

private theorem operand_poly (S : ℕ) : PolyCost (operand S) 8 := by
  have NK := (ring_upper S).mul (width_upper S)
  have half := ((PolyCost.const 1).mul ((PolyCost.const 2).mul (digits_upper S))).mul NK
  apply ((half.add half).add NK).mono
  intro n
  rw [operand_eq]
  rfl

private noncomputable def initialWord (S : ℕ) (hS : 0 < S) (n : ℕ) (j : Fin 120) := initial S hS n (bank (tWd j))

private noncomputable def bound (S : ℕ) (hS : 0 < S) (n d : ℕ) :=
  max (if 8 ≤ d then operand S n else 0)
    (Finset.univ.sup fun j : Fin 120 => if rank j ≤ d then initialWord S hS n j else 0)

private theorem bound_mono (S n : ℕ) (hS : 0 < S) : Monotone (bound S hS n) := by
  intro a b hab
  apply max_le_max
  · split_ifs <;> omega
  · apply Finset.sup_mono_fun; intro j _; split_ifs <;> omega

private theorem bound_covers (S n : ℕ) (hS : 0 < S) (i : Fin 120) :
    initialWord S hS n i ≤ bound S hS n (rank i) := by
  apply le_trans _ (le_max_right ..)
  exact (by simp : initialWord S hS n i ≤ (if rank i ≤ rank i then initialWord S hS n i else 0)).trans
    (Finset.le_sup (f := fun j => if rank j ≤ rank i then initialWord S hS n j else 0) (Finset.mem_univ i))

open SigabaNeo.Encode Fresh

private theorem initial_degree (S : ℕ) (hS : 0 < S) (i : Fin 120) :
    LeadingDegree (fun n => initialWord S hS n i) (rank i) := by
  have peak := LeadingDegree.of_polyCost (BggLoaderCost.both_loader_bounds S hS).2
  by_cases stream : i = GS ∨ i = GST
  · rcases stream with rfl | rfl
    · exact peak.mono (fun n => le_supB (initial S hS n) (bank (tWd GS)))
    · exact peak.mono (fun n => le_supB (initial S hS n) (bank (tWd GST)))
  let N := fun n => degree (parameterIndex S n)
  let K := fun n => modulusBits (parameterIndex S n)
  let V := bitWidth S
  let one := fun n => simOneW (N n) (K n) (K n+1) 1 (gadW (N n) (K n) (K n+1))
  let step := fun n => simStepJW (N n) (K n) (K n+1) 1 1 (gadW (N n) (K n) (K n+1)) (ginvW (N n) (K n) (K n+1))
  let zero := fun n => fV (V n) (step n) (one n) (one n)
  let slot := fun n => (Enum.list (α := BI (N n) (K n+1))).length * V n
  have width : LeadingDegree V 8 := (LeadingDegree.of_polyCost (operand_poly S)).mono
    (fun n => (operand_eq S n).ge)
  have slots : LeadingDegree slot 16 := by
    simp only [slot,Enum.length_prod,RingBTVW.Algo.len_fin]
    exact ((constRate 2).mul (((constRate 2).mul (LeadingDegree.of_polyCost (digits_upper S))).mul
      ((LeadingDegree.of_polyCost (digits_upper S)).mul (LeadingDegree.of_polyCost (ring_upper S))))).mul width
  have h1 (n : ℕ) : (one n).length = V n := by
    simp [one,V,N,K,bitWidth,simOneW,length_jointW,length_gadW,lenA,length_oneW]
  have h0 (n : ℕ) : (zero n).length = V n :=
    (stepSpec_simTop (N n) (K n) (K n+1) 1).len _ _ (by simp [V,bitWidth,N,K]) (by simp [V,bitWidth,N,K])
  apply (wire_degree S N K V slot one zero (LeadingDegree.of_polyCost (ring_upper S))
    (LeadingDegree.of_polyCost (width_upper S)) width slots h1 h0 (tree_degree S) i).mono
  intro n
  have h := (BggLoaderCost.static_lengths S n (N n) (K n) (columns (parameterIndex S n)) (tWd i)
    (fun e => stream (Or.inl (tWd_inj e))) (fun e => stream (Or.inr (tWd_inj e))) (Decryption.circuitEntry S hS n)).1
  apply h.le.trans
  simp only [bggTemplate,enc_tWd]
  exact le_rfl

private theorem bound_degree (S : ℕ) (hS : 0 < S) (d : ℕ) :
    LeadingDegree (fun n => bound S hS n d) d := by
  have first : LeadingDegree (fun n => if 8 ≤ d then operand S n else 0) d := by
    split_ifs with h
    · exact (LeadingDegree.of_polyCost (operand_poly S)).weaken h
    · exact (constRate 0).weaken (Nat.zero_le d)
  have second (j : Fin 120) : LeadingDegree (fun n => if rank j ≤ d then initialWord S hS n j else 0) d := by
    split_ifs with h
    · exact (initial_degree S hS j).weaken h
    · exact (constRate 0).weaken (Nat.zero_le d)
  simpa [bound] using first.max (leading_sup _ second Finset.univ)

private theorem base_peak (S : ℕ) : PolyCost (fun n => supB (bs S n)) 17 := by
  have env : Degrees (cipherStepEnv S) [17,4,2,2,0] :=
    .cons ((PolyCost.const 0).weaken (by decide)) <| .cons (ring_upper S) <| .cons (width_upper S) <|
      .cons (digits_upper S) <| .cons (PolyCost.const 1) .nil
  have check : ∀ i : Fin 132, pDegree [17,4,2,2,0] (aGet StepT.σSt2 i.val) ≤ 17 := by decide +kernel
  exact poly_sup _ (fun i => (env.polyCost _).weaken (check i)) Finset.univ

private noncomputable abbrev ambient (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  max (supB (initial S hS n)) (supB (bs S n))

private theorem ambient_poly (S : ℕ) (hS : 0 < S) : PolyCost (ambient S hS) 17 :=
  (BggLoaderCost.both_loader_bounds S hS).2.max (base_peak S)

private theorem bound_peak (S n : ℕ) (hS : 0 < S) (d : ℕ) : bound S hS n d ≤ ambient S hS n := by
  apply max_le
  · split_ifs
    · exact (le_supB (bs S n) 0).trans (le_max_right ..)
    · exact Nat.zero_le _
  · apply Finset.sup_le; intro j _; split_ifs
    · exact (le_supB (initial S hS n) _).trans (le_max_left ..)
    · exact Nat.zero_le _

private noncomputable abbrev wordCap (S : ℕ) (hS : 0 < S) (n : ℕ) (j : Fin 120) :=
  bound S hS n (rank j)
private noncomputable abbrev cap (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  embedF bank (fun _ => ambient S hS n) (encB (bs S n) (operand S n) (wordCap S hS n))

private theorem cap_peak (S n : ℕ) (hS : 0 < S) : supB (cap S hS n) ≤ ambient S hS n := by
  apply Finset.sup_le; intro i _
  rcases embedF_cases bank (fun _ => ambient S hS n) (encB (bs S n) (operand S n) (wordCap S hS n)) i with ⟨_,h⟩ | ⟨j,_,h⟩
  · exact h.le
  apply h.le.trans
  rcases tape_cases j with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩ | rfl | rfl | rfl
  · exact (encB_tS ..).le.trans ((le_supB (bs S n) j).trans (le_max_right ..))
  · exact (encB_tTV ..).le.trans ((le_supB (bs S n) 0).trans (le_max_right ..))
  · exact (encB_tWd ..).le.trans (bound_peak S n hS _)
  all_goals rw [encB_hi _ _ _ _ (by decide)]; exact Nat.zero_le _

private theorem init_fits (S n : ℕ) (hS : 0 < S) : initial S hS n ≤ cap S hS n := by
  intro i
  rcases embedF_cases bank (fun _ => ambient S hS n) (encB (bs S n) (operand S n) (wordCap S hS n)) i with ⟨_,h⟩ | ⟨j,rfl,h⟩
  · exact (le_supB (initial S hS n) i).trans ((le_max_left ..).trans_eq h.symm)
  apply le_trans _ h.ge
  have static (t : Fin 256) (a : t ≠ tWd GS) (b : t ≠ tWd GST) :=
    (BggLoaderCost.static_lengths S n (degree (parameterIndex S n)) (modulusBits (parameterIndex S n)) (columns (parameterIndex S n)) t a b (Decryption.circuitEntry S hS n)).1
  rcases tape_cases j with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩ | rfl | rfl | rfl
  · rw [encB_tS]; exact (loaded_gate_inputs S n hS).1 j
  · apply (static tTV (by decide) (by decide)).le.trans
    rw [bggTemplate,enc_tTV,List.length_replicate,encB_tTV,operand_eq]
  · rw [encB_tWd]; exact bound_covers S n hS j
  · exact (static tX0 (by decide) (by decide)).le.trans (by simp [bggTemplate])
  · exact (static tX1 (by decide) (by decide)).le.trans (by simp [bggTemplate])
  · exact (static tX2 (by decide) (by decide)).le.trans (by simp [bggTemplate])

private abbrev arithmetic := simStepP ginvTopP

/-- Upper degree of the BGG interpreter on its installed, 796-tape decryption bank. -/
theorem loaded_upper (S : ℕ) (hS : 0 < S) : LeadingDegree (FieldCost.loadedClock S hS) 48 := by
  let M := ambient S hS
  let V := operand S
  let B := wordCap S hS
  let β := cap S hS
  let T := fun n => (map (eS.trans bank) arithmetic).timeBoundT (β n)
  let G := fun n => (2*M n+3)*(2*(7+6*V n)+4) + T n
  have fits (n : ℕ) : β n ∘ (eS.trans bank) ≤ bs S n := by
    intro i
    exact ((embedF_apply_self bank (fun _ => M n) (encB (bs S n) (V n) (B n)) (tS i)).trans (encB_tS ..)).le
  have peak := (ambient_poly S hS).mono (fun n => cap_peak S n hS)
  have ar : PolyCost T 33 := bgg_physical_clock S _ _ fits peak (fun n =>
    (BggLoaderCost.circuit_reference S n hS).1.trans (init_fits S n hS _))
  have cg : LeadingDegree G 33 := by
    apply LeadingDegree.of_polyCost
    exact (((((PolyCost.const 2).mul (ambient_poly S hS)).add (PolyCost.const 3)).mul
      (((PolyCost.const 2).mul ((PolyCost.const 7).add ((PolyCost.const 6).mul (operand_poly S)))).add
        (PolyCost.const 4))).add ar)
  have upper := time_rate (LeadingDegree.of_polyCost (ambient_poly S hS))
    (LeadingDegree.of_polyCost (operand_poly S)) cg (fun j => bound_degree S hS (rank j)) interpreter
  rw [interpreter_rate] at upper
  apply upper.mono
  intro n
  apply (timeBoundT_mono _ (init_fits S n hS)).trans
  have valid := valid_of_rank interpreter copies_fit (bound S hS n) (bound_mono S n hS) (V n)
    (by exact (show V n ≤ (if 8 ≤ 8 then operand S n else 0) by simp [V]).trans (le_max_left ..))
  apply physicalTime_sound cipherTopCert bank (M n) (V n) (G n) (bs S n 0) (B n) (β n)
    (cap_peak S n hS) _ _ _ _ interpreter valid
  · exact ((embedF_apply_self bank (fun _ => M n) (encB (bs S n) (V n) (B n)) (tTV)).trans (encB_tTV ..)).le
  · intro j; exact ((embedF_apply_self bank (fun _ => M n) (encB (bs S n) (V n) (B n)) (tWd j)).trans (encB_tWd ..)).le
  · intro c ok
    exact placed_cap cipherTopCert bank (bs S n) (V n) (arithmetic.timeBoundT (bs S n)) (M n) (B n)
      le_rfl le_rfl (fun _ h => timeBoundT_mono _ h)
      (fun l h i => ((StepT.xsound_simStepP (cipherStepEnv S n) trivial _ h).1 i).trans
        (aLe_spec _ StepT.aLe_out_top i.val)) c ok
  · intro d a b
    exact placed_gate cipherTopCert bank (bs S n) (V n) (M n) (B n) le_rfl le_rfl
      (cap_peak S n hS) (stepSpec_simTop 1 1 2 1).noGrow d a b

end AdvancedEncryption.RingBTVW.LayerProgram.BggClockUpper
