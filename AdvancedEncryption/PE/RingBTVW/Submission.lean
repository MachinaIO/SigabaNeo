import PE.Utils.LinearUseCost
import PE.RingBTVW.Family.Correct
import PE.RingBTVW.Family.LiteralLower
import PE.RingBTVW.Family.KeySumLower
import PE.RingBTVW.Family.SetupCharge
import PE.RingBTVW.Family.KeyDegree
import PE.RingBTVW.Family.DecryptionDegree
import PE.RingBTVW.Family.EncryptionLower
import PE.RingBTVW.Family.StageCost
import PE.RingBTVW.Family.StreamStages
import PE.RingBTVW.Family.StreamClock

/-! # Ring-BTVW predicate encryption for the width-eight branching-program family -/

namespace AdvancedEncryption.RingBTVW.Sub

open SigabaNeo AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

def deps : PropIndex → List (Premise Family.registry)
  | .attributeHiding => [Family.premise .three, Family.premise .five]
  | .correctness | .expressiveness => []

noncomputable def submission (t : Growth) : Submission (primitive w8) Family.registry where
  impl := Family.publicImplementation
  deps := deps
  N := t

theorem valid_submission (t : Growth) : (submission t).Valid (Registry.initial Family.assumptions) := by
  intro i d hd
  cases i with
  | correctness | expressiveness => exact absurd hd List.not_mem_nil
  | attributeHiding =>
    change d ∈ [Family.premise .three, Family.premise .five] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact Family.valid _

/-- The logical obligations hold for the compiled family. Ranking it at a rate requires
matching cost bounds for that rate. -/
theorem spec_iff_tight_cost (t : Growth) :
    Spec (primitive w8) Family.registry (submission t) ↔
      TightCost (fun n => cost (linearUseParams n) (Family.publicImplementation n)) t := by
  constructor
  · exact fun certified => certified.2
  intro costProof
  apply spec_of_pointwise (submission t) (fun _ => Family.correct) (fun _ => Family.expressive) _ costProof
  intro h
  have resources := Family.polynomial_reductionCost Family.polynomial_sampler_states Family.polynomial_stream_states
    Family.polynomial_stream
  exact Family.hiding_of_budget (costLe_quasiPolynomial resources) (by decide)
    (h _ (List.mem_cons_self ..)) (h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- The sum of the four public machine charges, including their descriptions. -/
theorem charged_degree : PolyCost
    (fun n => cost (familyParams n) (Family.publicImplementation n)) 352 := by
  apply (((Family.public_setup_degree.add Family.KeyCost.public_key_degree).add
    Family.Encryption.public_enc_degree).add Family.Decryption.public_dec_degree).mono
  intro n
  simp only [cost, familyParams, Machine.cost, Nat.one_mul]
  omega

theorem polynomial_upper : CostLe
    (fun n => cost (familyParams n) (Family.publicImplementation n))
    (.polynomial 352 (by decide)) := charged_degree.costLe (by decide)

/-- At degree 52 the stream upper bound matches the lower bound of public KeyGen. -/
theorem tight_public_key_of_stream (hs : Family.KeyCost.StreamCharge 52) :
    TightCost (fun n => ((Family.publicImplementation n).machine .keyGen).cost)
      (.polynomial 52 (by decide)) := by
  apply TightCost.of_polynomial _
    ((Family.KeyCost.public_key_of_stream (by decide) hs).costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have clock := Family.key_time_of_stream_lower (Family.Register.stream_sum_lower n)
  have lower : n^52 ≤ ((Family.publicImplementation n).machine .keyGen).cost :=
    clock.trans (Nat.le_add_right ..)
  convert (show (n : ℝ)^52 ≤ (((Family.publicImplementation n).machine .keyGen).cost : ℝ) by
    exact_mod_cast lower) using 1 <;> norm_num

/-- A degree-52 charge for the initialized stream bounds all four public machines. -/
theorem total_cost_of_stream (hs : Family.KeyCost.StreamCharge 52) :
    PolyCost (fun n => cost (familyParams n) (Family.publicImplementation n)) 52 := by
  apply (((Family.public_setup_degree.add (Family.KeyCost.public_key_of_stream (by decide) hs)).add
    Family.Encryption.public_enc_degree).add (Family.Decryption.public_dec_of_stream hs)).mono
  intro n
  simp only [cost,familyParams,Machine.cost,Nat.one_mul]
  omega

/-- Pointwise total for one Setup and n invocations each of KeyGen, Enc and Dec. -/
theorem total_cost_bounds : ∃ C : ℕ, ∀ n,
    n^53 ≤ cost (linearUseParams n) (Family.publicImplementation n) ∧
    cost (linearUseParams n) (Family.publicImplementation n) ≤ C*(n+1)^53 :=
  linearUse_bounds (total_cost_of_stream Family.Register.stream_charge) fun n =>
    Family.key_time_of_stream_lower (Family.Register.stream_sum_lower n)

theorem tight_public_cost :
    TightCost (fun n => cost (linearUseParams n) (Family.publicImplementation n))
      (.polynomial 53 (by decide)) :=
  tight_of_cost_bounds (d := 53) (by decide) total_cost_bounds

theorem degree_fifty_three_spec :
    Spec (primitive w8) Family.registry (submission (.polynomial 53 (by decide))) :=
  (spec_iff_tight_cost _).mpr tight_public_cost

/-- A submission of this implementation has a unique certified cost rate. -/
theorem certified_degree {t : Growth} (h : Spec (primitive w8) Family.registry (submission t)) :
    t = Growth.polynomial 53 (by decide) :=
  ((spec_iff_tight_cost t).mp h).unique tight_public_cost

end AdvancedEncryption.RingBTVW.Sub
