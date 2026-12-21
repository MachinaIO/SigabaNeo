import PE.GrowingBranchingProgram
import SigabaNeoStd.Lattices.Estimator.CircularMersenne
import SigabaNeoStd.Lattices.Automorphism.Basis

/-!
# The growing-branching-program problem

Predicate encryption (`PredicateEncryption`) for read-once branching programs with one fresh byte
at each security-indexed layer (`PE.GrowingBranchingProgram`), as a `sigaba problem`: the
attributes, messages and required predicates are fixed, correctness and attribute hiding are
asked at `2^κ`, and each submission chooses its own predicate descriptions (`Pred`), its machines
and their costs.

**Assumptions.** The problem allows three registered lattice assumptions, each a family over the
state count `S` with its parameter schedule written out here (it depends on no implementation):

* `circularRingLWE`: circular Ring-LWE at `circularParameters`, strength `2^{7κ}`;
* `ringLWEShort`, `ringLWELong`: decision Ring-LWE at `ringLWEShortParameters` and
  `ringLWELongParameters` (the same ring, few or many samples), strength `2^{8κ}`.

`primitive_eq` checks that the problem is the primitive `Growing.primitive` the implementations'
proofs work with.
-/

namespace AdvancedEncryption.PE.BranchingProgram.Growing

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices SigabaNeo.Lattices.Estimator.CircularMersenne

/-! ### Parameter schedules -/

/-- The automorphism indices of the `2b` helpers of circular Ring-LWE over a ring of degree `N`
with `2^b` automorphisms: `g^{2^t}` and `g^{2^b − 2^t}` for `t < b` (in this order), with the
generator `g = 1 + 2N / 2^b`. -/
def helperIndices (N b : ℕ) : List ℕ :=
  List.ofFn fun j : Fin (b * 2) =>
    gGen N (2 ^ b) ^ (if (j : ℕ) % 2 = 0 then 2 ^ ((j : ℕ) / 2) else 2 ^ b - 2 ^ ((j : ℕ) / 2))

/-- The circular Ring-LWE parameters for the state count `S` at the index `n`: with
`b = ⌈log₂ 256 S⌉` and `u = (b + 16)(n + 1)`, the ring of degree `N = 2^{b + 1 + 2⌊log₂(n+1)⌋}`
modulo `2^K − 1` with `K = 1024 u²`, `CBD(16)` secrets and errors, `3NK + 408u + K + 1 + 2bK`
plain samples, the helpers `helperIndices N b`, and gadget length `K`. -/
def circularParameters (S n : ℕ) : CircularRingLWE.Params :=
  let b := Nat.clog 2 (S * 256)
  let u := (b + 16) * (n + 1)
  let N := 2 ^ (b + 1 + 2 * (n + 1).log2)
  let K := 1024 * u ^ 2
  circParams N K (3 * (N * K) + 408 * u + K + 1 + K * (b * 2))
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) (helperIndices N b) K

/-- The scale `r = ⌈log₂ ⌈(128 (3 + 1020 S n)) / 128⌉⌉` of the Ring-LWE parameters. -/
def ringScale (S n : ℕ) : ℕ := Nat.clog 2 ((128 * (3 + n * (S * 1020)) + 127) / 128)

/-- The Ring-LWE parameters with few samples: degree `2^{36 + 4r}`, modulus `2^K` with
`K = 2^{27 + 2r}`, `CBD(16)` secrets and errors, and `2 (K + 1)` samples. -/
def ringLWEShortParameters (S n : ℕ) : RingLWE.Params :=
  let K := 2 ^ (27 + 2 * ringScale S n)
  ⟨2 ^ (36 + 4 * ringScale S n), 2 * (K + 1), 2 ^ K, .cbd 16, .cbd 16, by positivity⟩

/-- The Ring-LWE parameters with many samples: the ring of `ringLWEShortParameters`, and
`2^{65 + 6r} + 4 (K + 1) + 1` samples. -/
def ringLWELongParameters (S n : ℕ) : RingLWE.Params :=
  let K := 2 ^ (27 + 2 * ringScale S n)
  ⟨2 ^ (36 + 4 * ringScale S n), 2 ^ (65 + 6 * ringScale S n) + 2 * (K + 1) + 2 * (K + 1) + 1,
    2 ^ K, .cbd 16, .cbd 16, by positivity⟩

/-! ### Registered assumptions -/

/-- Circular Ring-LWE along `circularParameters`, at `2^{7κ}`. -/
sigaba register circularRingLWE (S : ℕ)
  strength growth(2 ^ (7 * κ))
  at size κ := CircularRingLWE.Game (circularParameters S κ)

/-- Decision Ring-LWE along `ringLWEShortParameters`, at `2^{8κ}`. -/
sigaba register ringLWEShort (S : ℕ)
  strength growth(2 ^ (8 * κ))
  at size κ := RingLWE.Game (ringLWEShortParameters S κ)

/-- Decision Ring-LWE along `ringLWELongParameters`, at `2^{8κ}`. -/
sigaba register ringLWELong (S : ℕ)
  strength growth(2 ^ (8 * κ))
  at size κ := RingLWE.Game (ringLWELongParameters S κ)

/-! ### The problem -/

/-- Read-once branching programs with `S` states over one fresh byte per security-indexed layer,
at `2^κ`, over the registered lattice assumptions. -/
sigaba problem GrowingBranchingPE (S : ℕ) (hS : 0 < S) : PredicateEncryption where
  Attr := (univ S hS κ).Attr
  Msg := (univ S hS κ).Msg
  Required := BranchingPrograms S hS κ
  Pred := ?
  implementation := ?
  correctness.t := growth(2 ^ κ)
  attributeHiding.t := growth(2 ^ κ)
  cost setup enc keyGen dec := ?
  assumptions := ? ⊆ [circularRingLWE, ringLWEShort, ringLWELong]
  oracles := ? ⊆ []

/-- The problem is the primitive the implementations' proofs use. -/
theorem primitive_eq (S : ℕ) (hS : 0 < S)
    (Pred : (n : ℕ) → FunctionClass (univ S hS n).Attr Bool) :
    GrowingBranchingPE S hS Pred = primitive S hS Pred := rfl

end AdvancedEncryption.PE.BranchingProgram.Growing
