import PE.BranchingProgram
import PE.AgreementHiding

/-! Read-once branching programs with one fresh byte at each security-indexed layer. -/

namespace AdvancedEncryption.PE.BranchingProgram.Growing

abbrev Attribute (n : ℕ) := Fin n → Symbol w8

def encAttribute (n : ℕ) : Attribute n ↪ List Bool where
  toFun x := (List.ofFn x).flatMap (symbolBits w8)
  inj' _ _ h := List.ofFn_injective (flatMap_symbolBits_injective w8 h)

theorem attribute_length {n : ℕ} (x : Attribute n) : (encAttribute n x).length = 8*n := by
  change ((List.ofFn x).flatMap (symbolBits w8)).length = 8*n
  rw [List.length_flatMap]
  simp only [Function.comp_def, List.map_ofFn, length_symbolBits,
    List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Nat.mul_comm _ _

/-- At the empty index the output is constant. Every positive index has one output
layer preceded by exactly the transitions needed to read the other bytes. -/
def Program (states : ℕ) : ℕ → Type
  | 0 => Bool
  | t+1 => LayeredProgram (Symbol w8) states t

def output {S : ℕ} (positive : 0 < S) : (n : ℕ) → Program S n → Attribute n → Bool
  | 0, bit, _ => bit
  | t+1, F, x => F.output ⟨0, positive⟩ (fun i => x i.castSucc) (x (Fin.last t))

def univ (S : ℕ) (positive : 0 < S) (n : ℕ) : Universe where
  Attr := Attribute n
  Msg := Bool
  encAttr := encAttribute n
  encMsg := BranchingProgram.encMsg
  Req := Program S n
  req F x := output positive n F x = false
  desc := []

/-- The state count is chosen once for the whole family. -/
noncomputable def primitive (S : ℕ) (positive : 0 < S) : SigabaNeo.Primitive :=
  PredicateEncryption (univ S positive) linearUseParams SigabaNeo.Growth.linearExponent

open SigabaNeo

/-- A cost rate is matched by any function eventually equal to a matching one. -/
theorem matches_congr {f g : ℕ → ℕ} {r : CostRate} (hfg : ∀ᶠ n in Filter.atTop, f n = g n)
    (h : CostRate.Matches f r) : CostRate.Matches g r := by
  cases r with
  | none =>
    obtain ⟨K, hK⟩ := h
    exact ⟨K, by filter_upwards [hK, hfg] with n hn he; rwa [← he]⟩
  | some t =>
    refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
    · filter_upwards [h.upper ε hε, hfg] with n hn he; rwa [← he]
    · filter_upwards [h.lower ε hε, hfg] with n hn he; rwa [← he]

/-- Assemble a family submission from the numerical security reductions, the algorithm
laws at every size, and the cost of the machines built for those sizes. -/
theorem spec_of_pointwise {S : ℕ} {hS : 0 < S} {R : Registry} (u : Submission (primitive S hS) R)
    (hc : (∀ d ∈ u.deps .correctness, d.Holds) →
      ∀ n, Correct (univ S hS n) (linearUseParams n) (u.impl n))
    (he : (∀ d ∈ u.deps .expressiveness, d.Holds) →
      ∀ n, Expressive (univ S hS n) (linearUseParams n) (u.impl n))
    (hs : (∀ d ∈ u.deps .attributeHiding, d.Holds) →
      ∀ᶠ n in Filter.atTop, AttributeHiding (univ S hS n) (linearUseParams n) (u.impl n))
    (hcost : CostRate.Matches (fun n => cost (linearUseParams n) (u.impl n)) u.N) :
    Spec (primitive S hS) R u := by
  refine ⟨?_, matches_congr ?_ hcost⟩
  · intro i deps
    cases i with
    | correctness =>
      exact correctness_of_correct _ _ _ _ (hc deps)
    | expressiveness =>
      exact expressiveness_of_expressive _ _ _ _ (he deps)
    | attributeHiding =>
      exact Hiding.attributeHiding_of_indexed _ _ _ _
        (indexedHiding_of_concrete (univ S hS) linearUseParams u.impl
          (Filter.Eventually.of_forall (fun _ => le_rfl)) (hs deps))
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact (cost_eq _ _ _ n _ hn hn).symm

end AdvancedEncryption.PE.BranchingProgram.Growing
