import PE.ExpLUT.Family.LayerRegistry
import PE.RingBTVW.LayerRegistry

/-!
# The growing-branching-program problem

Predicate encryption (`PredicateEncryption`) for read-once branching programs with one fresh byte
at each security-indexed layer (`PE.GrowingBranchingProgram`), as a `sigaba problem`: the
attributes, messages and required predicates are fixed, correctness and attribute hiding are
asked at `2^κ`, and each submission chooses its own predicate descriptions (`Pred`), its machines
and their costs. The allowed assumptions are the registered lattice assumptions of the two
submissions, circular Ring-LWE (ExpLUT) and Ring-LWE (RingBTVW), with their parameter
schedules.

`primitive_eq` checks that the problem is the primitive `Growing.primitive` the implementations'
proofs work with.
-/

namespace AdvancedEncryption.PE.BranchingProgram.Growing

open SigabaNeo SigabaNeo.DSL

/-- Read-once branching programs with `S` states over one fresh byte per security-indexed layer,
at `2^κ`, over the registered circular Ring-LWE and Ring-LWE assumptions. -/
sigaba problem GrowingBranchingPE (S : ℕ) (hS : 0 < S) : PredicateEncryption where
  Attr := (univ S hS κ).Attr
  Msg := (univ S hS κ).Msg
  Required := BranchingPrograms S hS κ
  Pred := ?
  implementation := ?
  correctness.t := growth(2 ^ κ)
  attributeHiding.t := growth(2 ^ κ)
  cost setup enc keyGen dec := ?
  assumptions := ? ⊆ [ExpLUT.LayerFamily.assumptions (), RingBTVW.LayerProgram.assumptions ()]
  oracles := ? ⊆ []

/-- The problem is the primitive the implementations' proofs use. -/
theorem primitive_eq (S : ℕ) (hS : 0 < S)
    (Pred : (n : ℕ) → FunctionClass (univ S hS n).Attr Bool) :
    GrowingBranchingPE S hS Pred = primitive S hS Pred := rfl

end AdvancedEncryption.PE.BranchingProgram.Growing
