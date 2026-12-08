import PE.BranchingProgram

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
def primitive (S : ℕ) (positive : 0 < S) : SigabaNeo.Primitive :=
  indexedPE (univ S positive) linearUseParams SigabaNeo.Growth.linearExponent

open SigabaNeo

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
  refine ⟨?_, hcost⟩
  intro i deps
  cases i with
  | correctness => exact hc deps
  | expressiveness => exact he deps
  | attributeHiding =>
    exact indexedHiding_of_concrete (univ S hS) linearUseParams u.impl
      (Filter.Eventually.of_forall (fun _ => le_rfl)) (hs deps)

end AdvancedEncryption.PE.BranchingProgram.Growing
