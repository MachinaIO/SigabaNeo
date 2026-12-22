import PE.RingBTVW.LayerSimulatedKeys
import PE.RingBTVW.LayerRowKeyResources
import PE.RingBTVW.LayerHybridChain
import PE.RingBTVW.LayerHybridLoss
import PE.RingBTVW.LayerRegistry
import PE.RingBTVW.LayerReadRegisters
import PE.RingBTVW.LayerEncryptionLaw
import PE.RingBTVW.LayerEncryptionCost
import PE.RingBTVW.LayerDecryptionSize
import PE.RingBTVW.LayerBggClockUpper
import PE.RingBTVW.LayerKeyCost
import PE.RingBTVW.LayerKeySize
import PE.RingBTVW.LayerKeyClockLower
import PE.RingBTVW.LayerRecovery
import PE.RingBTVW.LayerSetupCost
import PE.GrowingBranchingProblem

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo PE.BranchingProgram

/-- The encryption clock is charged once per layer in the submitted workload. -/
theorem total_cost_lower_of_encryption (S : ℕ) (hS : 0 < S) (n : ℕ) (impl : Impl PE.sig)
    (usesEnc : impl.machine .enc = Encryption.machine S hS n) :
    n^41 ≤ PE.cost (linearUseParams n) impl := by
  have lower := Encryption.clock_lower S n hS
  rw [← usesEnc] at lower
  rw [show 41 = 40 + 1 by decide, pow_succ']
  apply (Nat.mul_le_mul_left n lower).trans
  simp only [PE.cost, linearUseParams, Nat.mul_add]
  omega

set_option maxHeartbeats 2400000 in
attribute [local irreducible] Decryption.machine FieldCost.loadedClock RegisterCost.remainder LeadingDegree PolyCost in
/-- Degree of one full decryption clock on the compiled growing-layer family. -/
theorem decryption_clock_degree (S : ℕ) (hS : 0 < S) :
    LeadingDegree (fun n => (Decryption.machine S n hS).time) 48 := by
  have rest : PolyCost (RegisterCost.remainder S hS) 41 := by
    unfold RegisterCost.remainder
    exact (RegisterCost.gsw_clock_upper S hS).add (Decryption.otherClock_upper S hS)
  apply ((BggClockUpper.loaded_upper S hS).add (LeadingDegree.of_polyCost rest)).mono
  intro n
  exact (RegisterCost.decryption_clock S n hS).le

theorem decryption_clock_tight (S : ℕ) (hS : 0 < S) :
    TightCost (fun n => (Decryption.machine S n hS).time) (.polynomial 48 (by decide)) := by
  apply TightCost.of_polynomial _ ((decryption_clock_degree S hS).costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have h := (BggClockLower.loaded_floor S n hS).trans (FieldCost.loadedClock_le_decryption S n hS)
  rw [one_mul]
  convert (show (n : ℝ)^48 ≤ ((Decryption.machine S n hS).time : ℝ) from by exact_mod_cast h) using 1
  norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
attribute [local irreducible] Decryption.machine LeadingDegree PolyCost in
/-- The harness pays for n invocations of Dec and a single physical transition table. -/
theorem decryption_charged_tight (S : ℕ) (hS : 0 < S) :
    TightCost (fun n => n*(Decryption.machine S n hS).time + (Decryption.machine S n hS).descLen)
      (.polynomial 49 (by decide)) := by
  let M n := Decryption.machine S n hS
  have states := Decryption.machine_states S hS
  have entry : PolyCost (fun n => Machine.entryBits 796 (M n).states 0) 1 := by
    simpa [Machine.entryBits] using (PolyCost.const (4+4*796)).add states.bitLength
  have reorder (a b c d : ℕ) : a*b*c*d ≤ a*c*b*d := by rw [mul_right_comm a b c]
  have table : PolyCost (fun n => (M n).descLen) 18 := by
    apply (((PolyCost.const (6*3^796)).mul states).mul entry).mono
    intro n
    have tapes : (M n).tapes = 796 := by unfold M Decryption.machine; rfl
    simp only [Machine.descLen,tapes,pow_zero,mul_one]
    exact reorder _ _ _ _
  have clocks := (LeadingDegree.of_polyCost PolyCost.index).mul (decryption_clock_degree S hS)
  have cost : LeadingDegree (fun n => n*(M n).time + (M n).descLen) 49 :=
    clocks.add (LeadingDegree.of_polyCost table)
  apply TightCost.of_polynomial _ (cost.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have clk := (BggClockLower.loaded_floor S n hS).trans (FieldCost.loadedClock_le_decryption S n hS)
  have lower : n^49 ≤ n*(M n).time + (M n).descLen := by
    rw [show 49 = 48 + 1 by decide,pow_succ']
    exact (Nat.mul_le_mul_left n clk).trans (Nat.le_add_right ..)
  rw [one_mul]
  convert (show (n : ℝ)^49 ≤ ((n*(M n).time + (M n).descLen : ℕ) : ℝ) from by exact_mod_cast lower) using 1
  norm_num

/-- Each decryption evaluates the BGG register stream on the shared data bank. -/
theorem implementation_cost_lower (S : ℕ) (hS : 0 < S) (n : ℕ) :
    n^49 ≤ PE.cost (linearUseParams n) (implementation S hS n) := by
  have lower : n^48 ≤ ((implementation S hS n).machine .dec).time :=
    (BggClockLower.loaded_floor S n hS).trans (FieldCost.loadedClock_le_decryption S n hS)
  rw [show 49 = 48 + 1 by decide, pow_succ']
  apply (Nat.mul_le_mul_left n lower).trans
  simp only [PE.cost, linearUseParams, Nat.mul_add]
  omega

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
attribute [local irreducible] PolyCost LeadingDegree in
/-- The table check and sampler share one loader. The check adds at most degree 34
to the clock, and the combined transition table has degree at most 18. -/
theorem guarded_key_bounds (S : ℕ) (hS : 0 < S) :
    LeadingDegree (fun n => (guardedKeyMachine S hS n).time) 41 ∧
      PolyCost (fun n => (guardedKeyMachine S hS n).descLen) 18 := by
  let L := keyInputBound S hS
  let Z n := TableFront.guardBound S n (L n)
  let v n := TableFront.samplerInput S n (L n)
  have input := keyInput_degree S hS
  have pb := (TableFront.predicateBound_degree S).weaken (by decide : 2 ≤ 17)
  have count : PolyCost (fun n => TableFront.guardCount S n) 17 :=
    ((TableFront.prepBound_degree S).weaken (by decide : 3 ≤ 17)).mono
      fun n => TableFront.prepP_pcount_le S n
  have gz : PolyCost Z 17 :=
    (PolyCost.const 2000).mul (((input.add count).add pb).add (PolyCost.const 2))
  have gs : PolyCost (fun n => (TableFront.guardP S n (L n)).size) 17 :=
    ((((PolyCost.const 40000).add ((PolyCost.const 37).mul input)).add
      ((PolyCost.const 36).mul pb)).add ((PolyCost.const 60).mul count)).mono
      fun n => TableFront.guardP_size _ _ _
  have st : PolyCost (fun n => (guardedKeyMachine S hS n).states) 17 := by
    apply (((key_states S hS).add gs).add (PolyCost.const 37)).mono
    intro n
    rw [guardedKeyMachine, TableFront.checked_states]
    exact le_rfl
  have entry : PolyCost (fun n => Machine.entryBits 257 (guardedKeyMachine S hS n).states 0) 1 := by
    simpa [Machine.entryBits] using (PolyCost.const (4+4*257)).add st.bitLength
  have table : PolyCost (fun n => (guardedKeyMachine S hS n).descLen) 18 := by
    apply (((PolyCost.const (6*3^257)).mul st).mul entry).mono
    intro n
    have tapes : (guardedKeyMachine S hS n).tapes = 257 := rfl
    simp only [Machine.descLen,tapes,pow_zero,mul_one]
    rw [mul_right_comm 6 _ (3^257)]
  have guard n := TableFront.checked_time S n (L n) (keySampler S n) (keySamplePorts 0)
  have sampler := key_clock_at S hS Z v gz fun n => (guard n).1
  have extra := (PolyCost.const 510).mul ((gz.add (PolyCost.const 1)).pow 2)
  exact ⟨(sampler.add (LeadingDegree.of_polyCost extra)).mono fun n => (guard n).2, table⟩

attribute [local irreducible] PolyCost LeadingDegree in
/-- KeyGen's n invocations plus its single compiled transition table. -/
theorem guarded_key_charged_upper (S : ℕ) (hS : 0 < S) :
    LeadingDegree (fun n => n*(guardedKeyMachine S hS n).time + (guardedKeyMachine S hS n).descLen) 42 :=
  ((LeadingDegree.of_polyCost PolyCost.index).mul (guarded_key_bounds S hS).1).add
    (LeadingDegree.of_polyCost (guarded_key_bounds S hS).2)

attribute [local irreducible] guardedKeyMachine LeadingDegree PolyCost in
/-- One key generation costs `Θ(n^41)`: the clock dominates the table, and the register
interpreter's NAND calls give the matching lower bound (`KeyClockLower.guarded_clock_floor`). -/
theorem key_cost_tight (S : ℕ) (hS : 0 < S) :
    TightCost (fun n => (guardedKeyMachine S hS n).cost) (.polynomial 41 (by decide)) := by
  let M n := guardedKeyMachine S hS n
  have table : PolyCost (fun n => (M n).descLen) 41 := (guarded_key_bounds S hS).2.weaken (by decide)
  have cost : LeadingDegree (fun n => (M n).time + (M n).descLen) 41 :=
    (guarded_key_bounds S hS).1.add (LeadingDegree.of_polyCost table)
  apply TightCost.of_polynomial _ (cost.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have lower : n^41 ≤ (M n).time + (M n).descLen :=
    (KeyClockLower.guarded_clock_floor S n hS).trans (Nat.le_add_right ..)
  rw [one_mul]
  convert (show (n : ℝ)^41 ≤ (((M n).time + (M n).descLen : ℕ) : ℝ) from by exact_mod_cast lower) using 1
  norm_num

/-- Tight total cost for n fresh byte layers, constant state count S, and n uses of each operation. -/
theorem implementation_cost_tight (S : ℕ) (hS : 0 < S) :
    TightCost (fun n => PE.cost (linearUseParams n) (implementation S hS n))
      (.polynomial 49 (by decide)) := by
  have leading {f : ℕ → ℕ} {d : ℕ} (hd : 0 < (d : ℚ))
      (h : TightCost f (.polynomial d hd)) : LeadingDegree f d := by
    intro ε hε
    filter_upwards [h.upper ε hε, Filter.eventually_gt_atTop (0 : ℕ)] with n hn hp
    simpa only [Growth.polynomial_bound _ _ hp,Rat.cast_natCast] using hn
  have setup := leading (d := 34) (by decide) (setup_cost_tight S hS)
  have enc := leading (d := 41) (by decide) (Encryption.charged_cost_tight S hS)
  have dec := leading (d := 49) (by decide) (decryption_charged_tight S hS)
  have all := ((setup.add (guarded_key_charged_upper S hS)).add enc).add dec
  have upper : LeadingDegree (fun n => PE.cost (linearUseParams n) (implementation S hS n)) 49 := by
    apply all.mono
    intro n
    simp only [PE.cost,linearUseParams,implementation,Machine.cost,Nat.mul_add]
    omega
  apply TightCost.of_polynomial _ (upper.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  rw [one_mul]
  convert (show (n : ℝ)^49 ≤ ((PE.cost (linearUseParams n) (implementation S hS n) : ℕ) : ℝ)
    by exact_mod_cast implementation_cost_lower S hS n) using 1
  norm_num


open scoped ENNReal

private theorem probability_of_message (p : PMF (List Bool)) (b : Bool) :
    (p.map (fun w => decide (w = [b]))) true = p [b] := by
  rw [PMF.map_apply, tsum_eq_single [b] (fun w hw => by simp [hw])]
  simp

set_option maxRecDepth 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an accepting compiled predicate the actual harness experiment returns the message
with probability at least one minus the scheme's failure bound. -/
theorem recovery_probability_word {S t : ℕ} (hS : 0 < S) (F : Growing.Program S (t+1)) (w : List Bool)
    (hw : (TableFront.prep S (t+1) w).length ≤ predicateBound S (t+1))
    (same : KeyFront.registerWord S (t+1) (TableFront.prep S (t+1) w) = encodedRegisters hS F)
    (x : Growing.Attribute (t+1)) (accepts : Growing.output hS (t+1) F x = false) (b : Bool) :
    let n := t+1
    1 - ((2 : ℝ≥0∞)^n)⁻¹ ≤
      PE.decryptLaw (Growing.univ S hS n) (linearUseParams n) (implementation S hS n)
        x w b [b] := by
  intro n
  have lower := recovery_probability hS (read_predicateWord hS F) x
    ((compiled_bit hS F x).trans accepts) b
  let p := PE.decryptLaw (Growing.univ S hS n) (linearUseParams n) (implementation S hS n)
    x w b
  have h' : (p.map (fun w => decide (w = [b]))) true =
      recovery S n (predicateWord hS F) (registerPredicate hS F) x b true :=
    congrArg (fun q : PMF Bool => q true) (Operations.decryptLaw_registers hS (.compiled hS F) _ (read_predicateWord hS F) w hw same x b)
  exact lower.trans_eq (h'.symm.trans (probability_of_message p b))

theorem compiled_recovery_probability {S t : ℕ} (hS : 0 < S) (F : Growing.Program S (t+1))
    (x : Growing.Attribute (t+1)) (accepts : Growing.output hS (t+1) F x = false) (b : Bool) :
    let n := t+1
    1 - ((2 : ℝ≥0∞)^n)⁻¹ ≤
      PE.decryptLaw (Growing.univ S hS n) (linearUseParams n) (implementation S hS n)
        x (Growing.tableWord hS n F) b [b] :=
  recovery_probability_word hS F _ (by rw [TableFront.prep_tableWord]; exact predicateWord_bound hS F)
    (by rw [TableFront.prep_tableWord]; exact KeyFront.registerWord_compiled hS F) x accepts b

/-- Correctness of the four clocked honest algorithms for every authorized input. -/
theorem correct (S : ℕ) (hS : 0 < S) (n : ℕ) :
    PE.Correct (Growing.univ S hS n) (linearUseParams n) (implementation S hS n) := by
  cases n with
  | zero =>
    intro x C _ b
    change 1 - ((2 : ℝ)^0)⁻¹ ≤ _
    simp
  | succ t =>
    intro x C auth b
    change Bool at b
    change Growing.Attribute (t+1) at x
    obtain ⟨pred,ok,lower⟩ := authorized_recovery hS _ rfl C x auth
    obtain ⟨bound,rfl⟩ := read_registers ok
    let p := PE.decryptLaw (Growing.univ S hS (t+1)) (linearUseParams (t+1))
      (implementation S hS (t+1)) x C b
    have eq := Operations.decryptLaw_registers hS (.decoded S (t+1) (TableFront.prep S (t+1) C)) _ ok C
      bound (KeyFront.registerWord_eq ..) x b
    have prob := lower b
    rw [← eq] at prob
    change 1 - ((2 : ENNReal)^(t+1))⁻¹ ≤ (p.map (fun w => decide (w = [b]))) true at prob
    rw [probability_of_message] at prob
    have realBound := ENNReal.toReal_mono (p.apply_ne_top _) prob
    have eps : ((2 : ENNReal)^(t+1))⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_pow₀ one_le_two)
    rw [ENNReal.toReal_sub_of_le eps ENNReal.one_ne_top, ENNReal.toReal_one] at realBound
    change 1 - ((2 : ℝ)^(t+1))⁻¹ ≤ (p [b]).toReal
    simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow] using realBound

/-! ### Execution costs -/

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
attribute [local irreducible] Decryption.machine LeadingDegree PolyCost in
/-- One decryption: its clock and its transition table. -/
theorem decryption_cost_tight (S : ℕ) (hS : 0 < S) :
    TightCost (fun n => (Decryption.machine S n hS).cost) (.polynomial 48 (by decide)) := by
  let M n := Decryption.machine S n hS
  have states := Decryption.machine_states S hS
  have entry : PolyCost (fun n => Machine.entryBits 796 (M n).states 0) 1 := by
    simpa [Machine.entryBits] using (PolyCost.const (4+4*796)).add states.bitLength
  have reorder (a b c d : ℕ) : a*b*c*d ≤ a*c*b*d := by rw [mul_right_comm a b c]
  have table : PolyCost (fun n => (M n).descLen) 18 := by
    apply (((PolyCost.const (6*3^796)).mul states).mul entry).mono
    intro n
    have tapes : (M n).tapes = 796 := by unfold M Decryption.machine; rfl
    simp only [Machine.descLen,tapes,pow_zero,mul_one]
    exact reorder _ _ _ _
  have cost : LeadingDegree (fun n => (M n).time + (M n).descLen) 48 :=
    (decryption_clock_degree S hS).add (LeadingDegree.of_polyCost table)
  apply TightCost.of_polynomial _ (cost.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have clk := (BggClockLower.loaded_floor S n hS).trans (FieldCost.loadedClock_le_decryption S n hS)
  have lower : n^48 ≤ (M n).time + (M n).descLen := clk.trans (Nat.le_add_right ..)
  rw [one_mul]
  convert (show (n : ℝ)^48 ≤ (((M n).time + (M n).descLen : ℕ) : ℝ) from by exact_mod_cast lower) using 1
  norm_num

/-- Each machine has the claimed tight cost. -/
theorem cost_tight (S : ℕ) (hS : 0 < S) (a : PredicateEncryption.Alg) :
    CostRate.Matches (fun n => ((PE.toImpl (implementation S hS n)).machine a).executionCost
      (Oracle.none.queryCost n))
      ((match a with
        | .setup => Growth.polynomial 34 (by decide)
        | .enc => Growth.polynomial 40 (by decide)
        | .keyGen => Growth.polynomial 41 (by decide)
        | .dec => Growth.polynomial 48 (by decide) : Growth) : CostRate) := by
  refine Growing.matches_congr (f := fun n => ((PE.toImpl (implementation S hS n)).machine a).cost)
    ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    symm
    apply Tape.Trace.FullClock.cost
    cases a <;> apply Tape.XProg.full_toMachineT
  cases a with
  | setup => exact setup_cost_tight S hS
  | enc =>
    exact Growing.tight_of_bounds (f := fun n => (Encryption.machine S hS n).cost) (d := 40)
      (by decide) (Encryption.cost_upper S hS) (Filter.Eventually.of_forall fun n =>
        (Encryption.clock_lower S n hS).trans (Nat.le_add_right ..))
  | keyGen => exact key_cost_tight S hS
  | dec => exact decryption_cost_tight S hS

/-! ### Attribute hiding -/

/-- The programs fit the implementation: `eval` authorizes the table word of a program for exactly
the attributes on which it outputs `false`, and any other word gets the empty key and is
authorized for nothing. -/
theorem fits (S : ℕ) (hS : 0 < S) (n : ℕ) :
    PE.Hiding.Fits (Growing.univ S hS n) (linearUseParams n) (implementation S hS n)
      (Growing.BranchingPrograms S hS n) :=
  Growing.fits_of_table _ (implementation_authorized_tableWord S hS n) fun _ hw =>
    ⟨fun msk => implementation_keyGen_invalid S hS n msk hw,
      fun x => implementation_not_authorized S hS n hw x⟩

/-- The computational obligation compares the actual submitted views at index n
with the two registered decisional problems. The simulator is fixed before the adversary. -/
def ReductionBound (S : ℕ) (hS : 0 < S) (C : ℕ → ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ A : Machine 3,
    PE.Admissible (Growing.univ S hS n) (linearUseParams n) (implementation S hS n) (simulator S hS n) A →
    ∀ D : Machine,
      let U := Growing.univ S hS n
      let p := linearUseParams n
      let I := implementation S hS n
      let P := Problem.decision ((PE.real U p I A).map PE.view) ((PE.ideal U p I (simulator S hS n) A).map PE.view)
      let gap := fun j R => Real.sqrt ((decisionProblem (latticeParameters (S,j) n)).gain R)
      ∃ R₃ R₅ Rᵢ : Machine,
        (∀ R ∈ [R₃,R₅,Rᵢ], (R.cost : ℝ) ≤ C n * ((A.cost+D.cost : ℕ) : ℝ)^2) ∧
        Real.sqrt (P.gain D) ≤ (hybridStat S n).toReal + gap .three R₃ + gap .five R₅ + gap .three Rᵢ

/-- Compiling each explicit word test with the stated clock and table budget suffices
for the reduction. Agreement is required only on the supported instance encodings. -/
theorem reduction_of_word_machines (S : ℕ) (hS : 0 < S) (C : ℕ → ℕ)
    (compileTests : ∀ᶠ t in Filter.atTop, ∀ (A : Machine 3) (D : Machine),
      PE.Admissible (Growing.univ S hS (t+1)) (linearUseParams (t+1)) (implementation S hS (t+1))
        (simulator S hS (t+1)) A →
      ∀ j : Hybrids.Step, ∃ R : Machine,
        (R.cost : ℝ) ≤ C (t+1) * ((A.cost+D.cost : ℕ) : ℝ)^2 ∧
        let par := latticeParameters (S,j.hybrid) (t+1)
        ∀ w ∈ (SigabaNeo.Lattices.ModuleLWE.realLaw par.toModule).support ∪
            (SigabaNeo.Lattices.ModuleLWE.idealLaw par.toModule).support,
          (R.run w) [true] = (Hybrids.wordTest hS t A D j w) true) : ReductionBound S hS C := by
  classical
  obtain ⟨t₀,ready⟩ := Filter.eventually_atTop.1 compileTests
  apply Filter.eventually_atTop.2
  refine ⟨t₀+1,?_⟩
  rintro (_|t) hn
  · omega
  intro A ha D
  let make := ready t (by omega) A D ha
  let R (j : Hybrids.Step) := (make j).choose
  have accept (j : Hybrids.Step) :
      let par := latticeParameters (S,j.hybrid) (t+1)
      Hybrids.experimentGap (SigabaNeo.Lattices.ModuleLWE.realLaw par.toModule)
        (SigabaNeo.Lattices.ModuleLWE.idealLaw par.toModule) (Hybrids.wordTest hS t A D j) =
        Real.sqrt ((decisionProblem par).gain (R j)) := by
    intro par
    rw [decisionProblem,Problem.gain,Real.sqrt_sq_eq_abs]
    unfold Hybrids.experimentGap Machine.acceptProb
    have eq (law : PMF (List Bool)) (mem : ∀ w ∈ law.support, w ∈
        (SigabaNeo.Lattices.ModuleLWE.realLaw par.toModule).support ∪
        (SigabaNeo.Lattices.ModuleLWE.idealLaw par.toModule).support) :
        (law.bind (Hybrids.wordTest hS t A D j)) true = (law.bind (R j).run) [true] := by
      simp only [PMF.bind_apply]
      apply tsum_congr
      intro w
      by_cases hw : w ∈ law.support
      · rw [(make j).choose_spec.2 w (mem w hw)]
      · simp [(law.apply_eq_zero_iff w).mpr hw]
    rw [eq _ (fun _ h => Or.inl h),eq _ (fun _ h => Or.inr h)]
  refine ⟨R .realThree,R .realFive,R .idealThree,?_,?_⟩
  · intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact (make _).choose_spec.1
  · have h := Hybrids.gain_le_word_tests hS t A D ha
    dsimp only at h
    rw [accept .realThree,accept .realFive,accept .idealThree] at h
    exact h

/-- The two local premises suffice for the pointwise hiding experiment. -/
abbrev HidingGoal (S : ℕ) (hS : 0 < S) : Prop :=
  (premise S .three).Holds → (premise S .five).Holds →
    ∀ᶠ n in Filter.atTop, PE.AttributeHiding (Growing.univ S hS n)
      (linearUseParams n) (implementation S hS n)

/-- Apply the costed hybrid argument to the two registered premises. -/
theorem hiding_of_reduction (S : ℕ) (hS : 0 < S) {C : ℕ → ℕ} {u : Growth}
    (hc : CostLe C u) (hu : u < Growth.linearExponent) (red : ReductionBound S hS C) :
    HidingGoal S hS := by
  intro h₃ h₅
  unfold ReductionBound at red
  filter_upwards [red,hybrid_gain_bound hS h₃ h₅ hc hu] with n hyb bound
  let sim := simulator S hS n
  refine ⟨sim,?_⟩
  intro A ha D
  let P := Problem.decision
    ((PE.real (Growing.univ S hS n) (linearUseParams n) (implementation S hS n) A).map PE.view)
    ((PE.ideal (Growing.univ S hS n) (linearUseParams n) (implementation S hS n) sim A).map PE.view)
  obtain ⟨r,s,v,cost,gap⟩ := hyb A ha D
  have positive : 0 < C n := by
    by_contra! zero
    have impossible := cost r (by simp)
    rw [Nat.eq_zero_of_le_zero zero,Nat.cast_zero,zero_mul] at impossible
    exact (not_le_of_gt (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) r.one_le_cost) : (0:ℝ) < r.cost)) impossible
  have sq := Real.sq_sqrt (P.gain_nonneg D)
  have h := bound (A.cost+D.cost) (Real.sqrt (P.gain D)) r s v
    (A.one_le_cost.trans (Nat.le_add_right ..)) positive (sq.le.trans (P.gain_le_one D))
    cost (by simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using gap)
  rw [sq] at h
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : n ≤ 2*n)) (P.gain_nonneg D)).trans h

/-- To finish the submission it suffices to realize the three tests on the parsed
rows. The degree of the input decoder is absorbed into the reduction overhead. -/
theorem hiding_of_row_tests (S : ℕ) (hS : 0 < S) {B : ℕ → ℕ} {d : ℕ} (budget : PolyCost B d)
    (tests : ∀ᶠ t in Filter.atTop, ∀ (A : Machine 3) (D : Machine),
      PE.Admissible (Growing.univ S hS (t+1)) (linearUseParams (t+1)) (implementation S hS (t+1))
        (simulator S hS (t+1)) A →
      ∀ j : Hybrids.Step, ∃ test : Machine,
        test.cost ≤ B (t+1) * (A.cost+D.cost)^2 ∧
        ∀ v : Hybrids.Rows S (t+1) j × Hybrids.Rows S (t+1) j,
          (test.run (Hybrids.rowWord S (t+1) j v)) [true] =
            (Hybrids.wordTest hS t A D j (SigabaNeo.Lattices.encodeRing v)) true) :
    HidingGoal S hS := by
  obtain ⟨C,poly,overhead⟩ := Hybrids.rowReduction_cost S
  have bound := (poly.mul budget).costLe (by omega)
  apply hiding_of_reduction S hS bound (Prod.Lex.left _ _ (by decide : (0:ℚ) < 1))
  apply reduction_of_word_machines
  filter_upwards [tests] with t ht
  intro A D ha j
  obtain ⟨test,cost,law⟩ := ht A D ha j
  refine ⟨Hybrids.rowReduction S (t+1) j test,?_,?_⟩
  · have h := (overhead (t+1) j test).trans (Nat.mul_le_mul_left _ cost)
    rw [← Nat.mul_assoc] at h
    exact_mod_cast h
  · intro par w hw
    obtain ⟨v,eq,run⟩ := Hybrids.rowReduction_on_support S (t+1) j test w hw
    rw [run,← eq]
    exact law v

/-- A machine which produces the guarded joint observation on each pair of rows
can be used with every distinguisher. Its linear dependence on the oracle
adversary gives the quadratic overhead allowed by the submission reduction. -/
theorem hiding_of_row_challengers (S : ℕ) (hS : 0 < S) {B : ℕ → ℕ} {d : ℕ} (budget : PolyCost B d)
    (challengers : ∀ᶠ t in Filter.atTop, ∀ A : Machine 3,
      PE.Admissible (Growing.univ S hS (t+1)) (linearUseParams (t+1)) (implementation S hS (t+1))
        (simulator S hS (t+1)) A →
      ∀ j : Hybrids.Step, ∃ M : Machine, M.cost ≤ B (t+1)*A.cost ∧
        ∀ v : Hybrids.Rows S (t+1) j × Hybrids.Rows S (t+1) j,
          M.run (Hybrids.rowWord S (t+1) j v) = (Hybrids.rowObservations hS t A j v).map
            (PE.Generic.postG (U := Growing.univ S hS (t+1)))) :
    HidingGoal S hS := by
  apply hiding_of_row_tests S hS ((PolyCost.const 650000).mul budget)
  filter_upwards [challengers] with t ht
  intro A D ha j
  obtain ⟨M, cost, law⟩ := ht A ha j
  refine ⟨M.andThenGuard D, ?_,fun v => Hybrids.guarded_row_test hS t A D M j v (law v)⟩
  have product := Nat.mul_le_mul (Nat.le_add_right A.cost D.cost) (Nat.le_add_left D.cost A.cost)
  calc
    _ ≤ 650000*M.cost*D.cost := M.cost_andThenGuard_le_mul D
    _ ≤ 650000*(B (t+1)*A.cost)*D.cost := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost)
    _ = (650000*B (t+1))*(A.cost*D.cost) := by ring
    _ ≤ (650000*B (t+1))*(A.cost+D.cost)^2 := by
      rw [pow_two]; exact Nat.mul_le_mul_left _ product

/-- The remaining efficiency obligation refers only to the compiled challengers'
explicit overhead. The registered row tests and their agreement with the hybrid games
are supplied by the implementation. -/
theorem hiding_of_row_factor (S : ℕ) (hS : 0 < S) {d : ℕ}
    (budget : PolyCost (fun n => Hybrids.rowFactor S n.pred hS .realThree +
      Hybrids.rowFactor S n.pred hS .realFive + Hybrids.rowFactor S n.pred hS .idealThree) d) :
    HidingGoal S hS := by
  apply hiding_of_row_challengers S hS budget
  apply Filter.Eventually.of_forall
  intro t A _ j
  refine ⟨Hybrids.rowMachine S t hS j A,(Hybrids.rowMachine_cost S t hS j A).trans ?_,
    Hybrids.rowMachine_law S t hS j A⟩
  apply Nat.mul_le_mul_right
  cases j <;> simp only [Nat.pred_succ] <;> omega

/-- Polynomial handler tables and query clocks suffice for the submitted scheme.
The input initialization, oracle inlining and postprocessing are already accounted for. -/
theorem hiding_of_handler_bounds (S : ℕ) (hS : 0 < S)
    (handlers : ∀ j : Hybrids.Step, ∃ s q : ℕ,
      (∀ o, PolyCost (fun t => (Hybrids.rowHandlers S t hS j o).states) s) ∧
      PolyCost (fun t => Hybrids.queryBudget S t hS j) q) :
    HidingGoal S hS := by
  have factor (j : Hybrids.Step) : ∃ d, PolyCost (fun t => Hybrids.rowFactor S t hS j) d := by
    obtain ⟨s,q,states,clock⟩ := handlers j
    exact Hybrids.rowFactor_poly S hS j states clock
  obtain ⟨_,three⟩ := factor .realThree
  obtain ⟨_,five⟩ := factor .realFive
  obtain ⟨_,ideal⟩ := factor .idealThree
  obtain ⟨C,h⟩ := (three.add five).add ideal
  apply hiding_of_row_factor S hS
  exact ⟨C,fun n => (h n.pred).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.pred_le n)) _))⟩

/-- At each hybrid the only remaining bounds are size, clock and output width of
the selection program and key-answer program on the inputs used by the reduction. -/
theorem hiding_of_selector_key_resources (S : ℕ) (hS : 0 < S)
    (resources : ∀ j : Hybrids.Step, ∃ a b c d e f,
      PolyCost (fun t => (Hybrids.rowSelector S t j).size) a ∧
      PolyCost (fun t => (Hybrids.selectedKeyProgram S t).size) b ∧
      PolyCost (fun t => (Hybrids.rowSelector S t j).timeBoundT (Hybrids.selectorInput S t hS j)) c ∧
      PolyCost (fun t => (Hybrids.rowSelector S t j).lenBoundT (Hybrids.selectorInput S t hS j) 0) d ∧
      PolyCost (fun t => (Hybrids.selectedKeyProgram S t).timeBoundT (Hybrids.keyInput S t hS j)) e ∧
      PolyCost (fun t => (Hybrids.selectedKeyProgram S t).lenBoundT (Hybrids.keyInput S t hS j) 0) f) :
    HidingGoal S hS := by
  apply hiding_of_handler_bounds S hS
  intro j
  obtain ⟨_,_,_,_,_,_,ss,ks,st,sw,kt,kw⟩ := resources j
  obtain ⟨s,states⟩ := Hybrids.rowHandler_states S hS j ss ks
  obtain ⟨q,clock⟩ := Hybrids.queryBudget_poly S hS j st sw kt kw
  exact ⟨s,q,states,clock⟩

/-- Row selection is polynomial for all three hybrids. Only the code size and clock of the
selected-key answer program remain as hypotheses of this reduction. -/
theorem hiding_of_key_resources (S : ℕ) (hS : 0 < S)
    (resources : ∀ j : Hybrids.Step, ∃ b e,
      PolyCost (fun t => (Hybrids.selectedKeyProgram S t).size) b ∧
      PolyCost (fun t => (Hybrids.selectedKeyProgram S t).timeBoundT (Hybrids.keyInput S t hS j)) e) :
    HidingGoal S hS := by
  apply hiding_of_selector_key_resources S hS
  intro j
  obtain ⟨a,c,d,ss,st,sw⟩ := Hybrids.selector_input_resources S hS j
  obtain ⟨b,e,ks,kt⟩ := resources j
  exact ⟨a,b,c,d,e,e,ss,ks,st,sw,kt,kt.mono fun t => Hybrids.selectedKey_width_le_clock S t _⟩

/-- The compiled simulator satisfies the pointwise attribute-hiding experiment. -/
theorem pointwise_hiding (S : ℕ) (hS : 0 < S) :
    HidingGoal S hS :=
  hiding_of_key_resources S hS (Hybrids.selected_key_input_resources S hS)

/-! ### The closed submission -/

open SigabaNeo.DSL Growing in
/-- RingBTVW at the problem's fixed width. Only attribute hiding requires a premise. -/
sigaba submission submission : GrowingBranchingPE where
  implementation := fun n => PE.toImpl (implementation Growing.width Growing.width_pos n)
  cost
    setup  := growth(κ ^ 34)
    enc    := growth(κ ^ 40)
    keyGen := growth(κ ^ 41)
    dec    := growth(κ ^ 48)
  oracles := []
  correctness assumes nothing
  expressiveness assumes nothing
  attributeHiding assumes
    ringLWE (shape := LayerProgram.problemSchedule Growing.width .three),
    ringLWE (shape := LayerProgram.problemSchedule Growing.width .five)
  proof
    correctness := by
      intro _ J _
      exact PE.correctness_of_correct universeAt programs programs linearUseParams
        _ (implementation Growing.width Growing.width_pos) (fun _ => rfl) (fun _ => le_rfl)
        (fun n F x hC => (implementation_authorized_tableWord Growing.width Growing.width_pos n F x).mpr
          (by simpa [programs, Growing.BranchingPrograms] using hC))
        (correct Growing.width Growing.width_pos) J
    expressiveness := by
      intro _ J _
      exact PE.expressiveness_of_classes universeAt programs programs
        _ _ (implementation Growing.width Growing.width_pos) (fun n r => ⟨r, fun _ => rfl⟩) J
    attributeHiding := by
      intro hd J _
      have h₃ : (premise Growing.width .three).Holds :=
        (premise_holds_iff Growing.width .three).mpr (hd _ (List.mem_cons_self ..))
      have h₅ : (premise Growing.width .five).Holds :=
        (premise_holds_iff Growing.width .five).mpr
          (hd _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      have hhide := PE.indexedHiding_of_concrete universeAt linearUseParams
        (implementation Growing.width Growing.width_pos)
        (Filter.Eventually.of_forall fun _ => le_rfl)
        (pointwise_hiding Growing.width Growing.width_pos h₃ h₅)
      exact PE.Hiding.attributeHiding_of_indexed universeAt programs programs linearUseParams
        _ _ (implementation Growing.width Growing.width_pos) (fun _ => rfl)
        (Filter.Eventually.of_forall (fits Growing.width Growing.width_pos)) hhide J
    cost setup := cost_tight Growing.width Growing.width_pos .setup
    cost enc := cost_tight Growing.width Growing.width_pos .enc
    cost keyGen := cost_tight Growing.width Growing.width_pos .keyGen
    cost dec := cost_tight Growing.width Growing.width_pos .dec

/-- Project the checked requirements and algorithm costs from the closed submission. -/
theorem submission_spec : Spec _ _ submission.data := submission.1

/-- The submission is eligible at the initial strengths of its own schedules. -/
theorem submission_valid :
    submission.data.Valid (Registry.initial Growing.GrowingBranchingPE.assumptions) :=
  submission.2

open Growing in
noncomputable def checkedSubmission :
    CheckedSubmission GrowingBranchingPE GrowingBranchingPE.registry :=
  ⟨submission.data, submission_spec⟩

end AdvancedEncryption.RingBTVW.LayerProgram
