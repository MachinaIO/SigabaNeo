import PE.RingBTVW.LayerKeySamplerLayout

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Tape Family RingBTVW.Algo

private def templateSpace (N K k d P B m : ℕ) :=
  1+N+K+N*K+B+(d+RingBTVW.Algo.nT k)*N+(d+RingBTVW.Algo.nT k)*N*K+k+2*k+d+RingBTVW.Algo.nT k+d*(N*K)+RingBTVW.Algo.nT k*(N*K)+2*k*(N*K)+d*N+
    P+(P+(d+RingBTVW.Algo.nT k)*N*K+2*k*(N*K))+m+2*k*N+2*k*(2*k*(N*K))

private theorem static_space (N K k d P : ℕ) (cf : RingBTVW.Prog.KeyCfg) (width : cf.sW.length = K)
    (i : Fin 101) : (tryStore N K k d P cf [] [] [] [] i).length ≤ templateSpace N K k d P cf.B cf.m := by
  unfold tryStore
  split
  · simp
  split <;> first
    | exact Nat.zero_le _
    | (simp [width,Tape.Prog.length_powW,templateSpace]; omega)
    | (rw [List.length_replicate]; split <;> unfold templateSpace <;> omega)

attribute [local irreducible] PolyCost
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

private theorem template_degree (S : ℕ) (hS : 0 < S) :
    let m := parameterIndex S
    let pub n := Decryption.publicWidth n (digit_capacity (m n)) (config (m n) (predicateBound S n))
    PolyCost (fun n => templateSpace (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
      (pub n) (boxBits (m n)) ((tryConfig (m n)).m)) 17 := by
  intro m pub
  have hP : PolyCost pub 17 := (Decryption.input_degree S hS).mono fun n => by
    dsimp only [pub,m,Decryption.inputBound]; omega
  have hB : PolyCost (fun n => boxBits (m n)) 2 := (PolyCost.const _).mul ((scale_upper S).pow 2)
  let lim n := templateSpace (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
    (pub n) (boxBits (m n)) ((tryConfig (m n)).m)
  have hlim : PolyCost lim 17 := by
    simp only [lim,templateSpace,proposal_length,RingBTVW.Algo.nT]
    apply PolyCost.weaken
    · with_reducible repeat' first | exact hP | exact hB | exact columns_upper S | exact digits_upper S
                                   | exact ring_upper S | exact width_upper S | exact PolyCost.const _
                                   | apply PolyCost.mul | apply PolyCost.add
    · decide
  exact hlim

/-- Uniform capacity for all blank proposal templates at the family's public width. -/
theorem proposal_template_capacity (S : ℕ) (hS : 0 < S) :
    ∃ L, PolyCost L 17 ∧ ∀ n (i : Fin 101),
      let m := parameterIndex S n
      let P := Decryption.publicWidth n (digit_capacity m) (config m (predicateBound S n))
      (tryStore (degree m) (modulusBits m) (digits m) (columns m) P
        (tryConfig m) [] [] [] [] i).length ≤ L n :=
  ⟨_, template_degree S hS, fun n i =>
    static_space _ _ _ _ _ _ (tryConfig_valid (parameterIndex S n) (predicateBound S n)).hsl i⟩

/-- Only the matrix and serialized master survive the initializer. Their length bounds
suffice to charge the real proposal at its entry in KeyGen. -/
private theorem proposal_space_of_inputs (S : ℕ) (hS : 0 < S) (l : ℕ → Fin 101 → ℕ)
    (matrix : PolyCost (fun n => l n 2) 17) (master : PolyCost (fun n => l n 91) 17) :
    let m := parameterIndex S
    let pub n := Decryption.publicWidth n (digit_capacity (m n)) (config (m n) (predicateBound S n))
    let entry n := proposalEntry (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
      (pub n) (tryConfig (m n)) (l n)
    PolyCost (fun n => supB (entry n)) 17 := by
  intro m pub entry
  let lim n := templateSpace (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
    (pub n) (boxBits (m n)) ((tryConfig (m n)).m)
  have hlim : PolyCost lim 17 := template_degree S hS
  let M n := max (max (l n 2) (l n 91)) (lim n)
  have bound : PolyCost (fun n => 4*M n) 17 := (PolyCost.const 4).mul ((matrix.max master).max hlim)
  apply bound.mono
  intro n
  exact proposalEntry_space _ _ _ _ _ _ _ (M n)
    ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..))
    (fun j => (static_space _ _ _ _ _ _ (tryConfig_valid (m n) (predicateBound S n)).hsl j).trans
      (le_max_right ..))

/-- Only the matrix and serialized master survive the initializer. Their length bounds
suffice to charge the real proposal at its entry in KeyGen. -/
theorem proposal_clock_of_inputs (S : ℕ) (hS : 0 < S) (l : ℕ → Fin 101 → ℕ)
    (matrix : PolyCost (fun n => l n 2) 17) (master : PolyCost (fun n => l n 91) 17) :
    let m := parameterIndex S
    let pub n := Decryption.publicWidth n (digit_capacity (m n)) (config (m n) (predicateBound S n))
    let entry n := proposalEntry (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
      (pub n) (tryConfig (m n)) (l n)
    PolyCost (fun n => ProgKeyR.keyTryRCoinsP.timeBoundT (entry n)) 36 := by
  intro m pub entry
  apply initialized_proposal_clock S hS l
  exact proposal_space_of_inputs S hS l matrix master

/-- Clock of the complete sampler called by the matrix evaluator, including template
installation, both master-key moves and the randomized rejection proposal. -/
theorem sample_clock_of_input (S : ℕ) (hS : 0 < S) (l : ℕ → Fin 101 → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    let m := parameterIndex S
    let pub n := Decryption.publicWidth n (digit_capacity (m n)) (config (m n) (predicateBound S n))
    PolyCost (fun n => (sampleProgram (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
      (pub n) (tryConfig (m n))).timeBoundT (l n)) 36 := by
  intro m pub
  let lim n := templateSpace (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
    (pub n) (boxBits (m n)) ((tryConfig (m n)).m)
  let M n := max (supB (l n)) (lim n)
  have hm : PolyCost M 17 := space.max (template_degree S hS)
  have pre := (PolyCost.const 100000).mul ((hm.add (PolyCost.const 1)).pow 2)
  have proposal := proposal_clock_of_inputs S hS l (space.mono fun n => le_supB _ 2)
    (space.mono fun n => le_supB _ 91)
  apply (pre.add proposal).mono
  intro n
  apply sampleProgram_prefix_bound _ _ _ _ _ _ _ (M n)
  · exact fun j => (le_supB _ j).trans (le_max_left ..)
  · exact fun j => (static_space _ _ _ _ _ _ (tryConfig_valid (m n) (predicateBound S n)).hsl j).trans
      (le_max_right ..)

/-- Peak output-tape length bound supplied to the framing stage after the proposal. -/
theorem sample_space_of_input (S : ℕ) (hS : 0 < S) (l : ℕ → Fin 101 → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    let m := parameterIndex S
    let pub n := Decryption.publicWidth n (digit_capacity (m n)) (config (m n) (predicateBound S n))
    PolyCost (fun n => supB ((sampleProgram (degree (m n)) (modulusBits (m n)) (digits (m n))
      (columns (m n)) (pub n) (tryConfig (m n))).lenBoundT (l n))) 17 := by
  intro m pub
  let entry n := proposalEntry (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
    (pub n) (tryConfig (m n)) (l n)
  have h : PolyCost (fun n => supB (entry n)) 17 := proposal_space_of_inputs S hS l
    (space.mono fun n => le_supB _ 2) (space.mono fun n => le_supB _ 91)
  apply ((PolyCost.const 2).mul h).mono
  intro n
  change supB (ProgKeyR.keyTryRCoinsP.lenBoundT (entry n)) ≤ 2 * supB (entry n)
  apply Finset.sup_le
  intro i _
  exact ((Prog.lenBoundT_mono _ (fun j => le_supB (entry n) j)) i).trans
    ((Prog.lenBoundT_const_le _ _ i).trans (ProgKeyR.lenBound_keyTryRCoinsP_le _))

theorem sample_size (S : ℕ) (hS : 0 < S) :
    let m := parameterIndex S
    let pub n := Decryption.publicWidth n (digit_capacity (m n)) (config (m n) (predicateBound S n))
    PolyCost (fun n => (sampleProgram (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
      (pub n) (tryConfig (m n))).size) 17 := by
  intro m pub
  let lim n := templateSpace (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
    (pub n) (boxBits (m n)) ((tryConfig (m n)).m)
  have bound : PolyCost lim 17 := template_degree S hS
  unfold sampleProgram
  simp only [XProg.size_seq,XProg.size_prog]
  refine PolyCost.add (a := 17) ?_ (PolyCost.const _)
  apply Tape.Prog.polySize_of_pcount _ (fun _ => setTapes_loopFree ..)
  apply (((PolyCost.const _).mul (bound.add (PolyCost.const 1))).add (PolyCost.const 1)).mono
  intro n
  exact setTapes_count _ _ (static_space _ _ _ _ _ _ (tryConfig_valid (m n) (predicateBound S n)).hsl) _

end AdvancedEncryption.RingBTVW.LayerProgram
