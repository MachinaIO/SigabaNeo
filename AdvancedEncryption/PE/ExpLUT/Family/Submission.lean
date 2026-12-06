import PE.Utils.LinearUseCost
import PE.ExpLUT.Family.CostLower
import PE.ExpLUT.Family.RedFinal
import PE.ExpLUT.Family.KeyCost
import SigabaNeoStd.Machines.Prog.HeaderCost
import PE.ExpLUT.Family.Registry
import PE.ExpLUT.Family.EncCost
import PE.ExpLUT.Family.SetupCost
import PE.ExpLUT.Family.DecCost
import PE.ExpLUT.Family.Correct
import PE.ExpLUT.Family.Hybrid
import PE.ExpLUT.Family.Reduction
import PE.Utils.Game.HandlersBP

/-! # Assembling the ExpLUT family from reduction components and their cost certificates -/

namespace AdvancedEncryption.ExpLUT.Family

open SigabaNeo SigabaNeo.Lattices Filter Prog
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram
open scoped ENNReal

noncomputable def submission (t : Growth) : Submission (primitive w8) registry where
  impl := implementation
  deps
    | .attributeHiding => [premise]
    | .correctness | .expressiveness => []
  N := t

theorem valid (t : Growth) : (submission t).Valid (Registry.initial fun (_ : Unit) => assumption) := by
  intro i d hd
  cases i <;> simp [submission] at hd
  subst d
  exact premise_valid

abbrev Components (n : ℕ) :=
  RedComps (dims n) (keyBox n) predLen (internalImpl n) (floodR (dims n) (floodBits n))

private theorem nonempty_cols (n : ℕ) : Nonempty (Wb (dims n)) := by
  refine ⟨⟨0, ?_⟩⟩
  change 0 < 3*((dims n).N*(dims n).K)+408*(n+1)
  omega

theorem hiding_of_components (rc : ∀ n, Components n) {t : Growth}
    (hc : CostLe (fun n => (rc n).const) t) (ht : t < Growth.linearExponent) (h : premise.Holds) :
    ∀ᶠ n in atTop, AttributeHiding (univ w8) (familyParams n) (implementation n) := by
  filter_upwards [eventually_six_bits h, PE.eventually_quad_budget hc ht,
    PublicHeader.eventually_header_budget] with n hard budget header
  letI := nonempty_cols n
  apply PublicHeader.attributeHiding (bits := 2*n)
  · have hC : (0:ℝ) < (rc n).const := by
      exact_mod_cast (show 0 < (rc n).const by unfold RedComps.const chainConst; omega)
    have hB : 64*((2:ℝ)^(2*n))^2*(rc n).const ≤ 2^(6*n) := by
      calc _ = (64*((2:ℝ)^n)^2*(rc n).const)*2^(2*n) := by rw [two_mul, pow_add]; ring
           _ ≤ 2^(4*n)*2^(2*n) := by gcongr
           _ = _ := by rw [← pow_add]; congr 1; omega
    have hS : statW (dims n) (floodError n) ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero)) (stat_le n)
    exact hiding_bound_of_reduction (D := dims n) (kb := keyBox n) (L := predLen)
      (impl := internalImpl n) (χs := cbdR (dims n) 16) (χ := cbdR (dims n) 16)
      (χfl := floodR (dims n) (floodBits n)) (εfl := floodError n) (Sim := simMachine (dims n)) (2*n) (impl_spec n) (real_cov n) (sim_cov n) le_rfl
      (simSpec (dims n)) (flooding n) hS (stat_budget n) (circParamsD (dims n)) (6*n) _
      hC hB hard (fun A Dm _ => redMachine_of_comps (rc n) rfl le_rfl le_rfl A Dm)
  · change 2^n * fixFactor (paramsWord bpUniverse (familyParams n)).length ≤ 2^(2*n)
    rwa [Generic.length_familyParamsWord_bp]

theorem spec_of_tight_cost {red cost : Growth}
    (hc : CostLe (fun n => (components n).const) red) (ht : red < Growth.linearExponent)
    (hi : TightCost (fun n => PE.cost (linearUseParams n) (implementation n)) cost) :
    Spec (primitive w8) registry (submission cost) := by
  apply spec_of_pointwise
  · exact fun _ => correct
  · exact fun _ => expressive
  · exact fun hs => hiding_of_components components hc ht (hs premise (by simp [submission]))
  · exact hi

/-- The index-dependent header preserves every internal polynomial bound of degree at least two. -/
theorem wrapped_degree (a : Alg) {d : ℕ}
    (h : PolyCost (fun n => ((internalImpl n).machine a).cost) d) :
    PolyCost (fun n => ((implementation n).machine a).cost) (max 2 d) := by
  have tapes (n) : ((internalImpl n).machine a).tapes = ((internalImpl 0).machine a).tapes := by
    cases a with
    | setup => trans 128 <;> rfl
    | keyGen => trans 105 <;> rfl
    | enc => trans 326 <;> rfl
    | dec => trans 256 <;> rfl
    | eval => rfl
  have hh : PolyCost (fun n => (PublicHeader.header (univ w8) (familyParams n)).length) 1 := by
    change PolyCost (fun n => (Turing.MultiTapeTM.frame (paramsWord bpUniverse (familyParams n))).length) 1
    simp only [Turing.MultiTapeTM.length_frame, Generic.length_familyParamsWord_bp]
    exact ((PolyCost.const 2).mul (((PolyCost.const 4).mul PolyCost.index).add
      (PolyCost.const 3))).add (PolyCost.const 1)
  exact Machine.polyCost_linearHeader tapes (PublicHeader.header (univ w8) params) hh h

set_option maxHeartbeats 3000000 in
attribute [local irreducible] PolyCost in
theorem public_setup_degree :
    PolyCost (fun n => ((implementation n).machine .setup).cost) 17 :=
  by
    apply wrapped_degree .setup (d := 17)
    simpa only [internalImpl] using setup_cost_degree

set_option maxHeartbeats 3000000 in
attribute [local irreducible] PolyCost in
theorem public_key_degree :
    PolyCost (fun n => ((implementation n).machine .keyGen).cost) 18 :=
  by
    apply wrapped_degree .keyGen (d := 18)
    simpa only [internalImpl] using KeyEval.key_cost_degree

set_option maxHeartbeats 3000000 in
attribute [local irreducible] PolyCost in
theorem public_decryption_degree :
    PolyCost (fun n => ((implementation n).machine .dec).cost) 17 :=
  by
    apply wrapped_degree .dec (d := 17)
    simpa only [internalImpl] using decryption_cost_degree

set_option maxHeartbeats 3000000 in
attribute [local irreducible] PolyCost in
theorem public_encryption_degree :
    PolyCost (fun n => ((implementation n).machine .enc).cost) 18 :=
  by
    apply wrapped_degree .enc (d := 18)
    simpa only [internalImpl] using encryption_cost_degree

/-- The charged sum includes all four clocks, transition tables and public header scans. -/
theorem cost_degree : PolyCost (fun n => PE.cost (familyParams n) (implementation n)) 18 := by
  have sum (p : Params) (m : Impl PE.sig) (hk : p.keyRuns = 1) (hr : p.runs = 1) :
      PE.cost p m = (((m.machine .setup).cost + (m.machine .keyGen).cost) +
         (m.machine .enc).cost) + (m.machine .dec).cost := by
    simp only [PE.cost, hk, hr, Nat.one_mul, Machine.cost]
    omega
  have h := ((public_setup_degree.add public_key_degree).add public_encryption_degree).add public_decryption_degree
  change PolyCost _ 18 at h
  exact h.mono fun n => (sum (familyParams n) (implementation n) rfl rfl).le

theorem polynomial_cost : Cslib.PolynomiallyBounded (fun n => PE.cost (familyParams n) (implementation n)) := by
  obtain ⟨C,hC⟩ := cost_degree
  exact Cslib.polynomiallyBounded_iff_le.mpr ⟨C,18,hC⟩

/-- The correctness and security obligations hold for the registered circular Ring-LWE premise. -/
theorem spec_iff_tight_cost (t : Growth) :
    Spec (primitive w8) registry (submission t) ↔
      TightCost (fun n => PE.cost (linearUseParams n) (implementation n)) t :=
  ⟨fun h => h.2, spec_of_tight_cost
    (costLe_quasiPolynomial (reduction_cost_of_key MidCost.key_resources)) (by decide)⟩

/-- Every admissible cost rate is a polynomial degree of at least fourteen. -/
theorem rate_polynomial {t : Growth} (spec : Spec (primitive w8) registry (submission t)) :
    t.d = 0 ∧ t.e = 1 ∧ 14 ≤ t.c ∧ t.c ≤ 19 := by
  have tight := (spec_iff_tight_cost _).mp spec
  have hi := tight.le_of_upper ((linearUse_upper cost_degree).costLe (by decide))
  have lo : Growth.polynomial 14 (by decide) ≤ t := by
    apply guard_clock_tight.le_of_upper
    intro ε hε
    filter_upwards [tight.upper ε hε, eventually_ge_atTop 1] with n hn hn1
    have mono : PE.cost (familyParams n) (implementation n) ≤
        PE.cost (linearUseParams n) (implementation n) := by
      simp only [PE.cost, familyParams, linearUseParams, Nat.one_mul]
      gcongr <;> exact Nat.le_mul_of_pos_left _ hn1
    exact (show (guardClock n : ℝ) ≤ PE.cost (linearUseParams n) (implementation n) by
      exact_mod_cast (guard_le_charged n).trans mono).trans hn
  change toLex ((0:ℚ),toLex ((1:ℚ),(14:ℚ))) ≤ toLex (t.d,toLex (t.e,t.c)) at lo
  change toLex (t.d,toLex (t.e,t.c)) ≤ toLex ((0:ℚ),toLex ((1:ℚ),(19:ℚ))) at hi
  simp only [Prod.Lex.le_iff, ofLex_toLex] at lo hi
  rcases lo with ld | ⟨ld,le⟩ <;> rcases hi with hd | ⟨hd,he⟩
  all_goals try linarith
  rcases le with s | ⟨le,lc⟩ <;> rcases he with r | ⟨he,uc⟩
  all_goals first | linarith | exact ⟨hd,he,lc,uc⟩

theorem rate_bounds {t : Growth} (spec : Spec (primitive w8) registry (submission t)) :
    Growth.polynomial 14 (by decide) ≤ t ∧ t < Growth.quasiPolynomial := by
  obtain ⟨hd,he,hc,_⟩ := rate_polynomial spec
  change toLex ((0:ℚ),toLex ((1:ℚ),(14:ℚ))) ≤ toLex (t.d,toLex (t.e,t.c)) ∧
    toLex (t.d,toLex (t.e,t.c)) < toLex ((0:ℚ),toLex ((2:ℚ),(1:ℚ)))
  simp [hd,he,Prod.Lex.le_iff,Prod.Lex.lt_iff,hc]

theorem not_spec_quasiPolynomial : ¬ Spec (primitive w8) registry (submission Growth.quasiPolynomial) :=
  fun h => (lt_irrefl _) (rate_bounds h).2

end AdvancedEncryption.ExpLUT.Family
