import PE.GrowingBranchingProgram
import PE.GrowingBranchingPadding
import SigabaNeoStd.Lattices.CircularRingLWE

/-!
# The growing-branching-program problem

Predicate encryption (`PredicateEncryption`) for read-once branching programs with one fresh byte
at each security-indexed layer (`PE.GrowingBranchingProgram`), as a `sigaba problem` without
parameters: the attributes, messages and predicates are fixed, correctness and attribute hiding
are asked at `2^κ`, and each submission chooses its machines and their costs. The programs
have `width` states, a positive constant whose value is left open, so a submission works for
every constant width (any smaller width is one of these after padding with unreachable states,
`exists_program_of_le_width`). The predicates are the programs themselves (`Required`
and `Pred` are both `programs`): every submission's `keyGen` and `dec` receive a program as its
canonical table word (`tableWord`), so all submissions are to one primitive and can be ranked
together.

**Assumptions.** The problem allows decision circular Ring-LWE (`circularRingLWE`) and decision
Ring-LWE (`ringLWE`). Neither fixes parameters or a strength: a shape is a `Schedule`, the
parameters at each size with the strength claimed for them, and each submission cites the families
at its own schedules. The problem depends on no implementation.

`primitive_eq` checks that the problem is the primitive `Growing.primitive` the implementations'
proofs work with.
-/

namespace AdvancedEncryption.PE.BranchingProgram.Growing

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices

/-! ### Registered assumptions

The problem fixes no parameters: a shape of each family is a parameter schedule with the strength
claimed for it, so each submission chooses both when it cites the family. A claimed strength stays
open to cryptanalysis, which lowers it at that shape (`Registry.lower`). -/

/-- A shape of the problem's assumption families: parameters at each size, and the strength
claimed for them. -/
structure Schedule (P : Type) where
  /-- The parameters at each size. -/
  params : ℕ → P
  /-- The strength claimed for the parameters. -/
  strength : Growth

/-- Decision circular Ring-LWE along a submission's schedule, at the strength it claims. -/
noncomputable def circularRingLWE : Assumption :=
  CircularRingLWE.decision (Shape := Schedule CircularRingLWE.Params) (fun θ n => θ.params n)
    (fun θ => θ.strength)

/-- Decision Ring-LWE along a submission's schedule, at the strength it claims. -/
noncomputable def ringLWE : Assumption :=
  RingLWE.decision (Shape := Schedule RingLWE.Params) (fun θ n => θ.params n)
    (fun θ => θ.strength)

/-! ### The problem -/

/-- Read-once branching programs with a constant number `width` of states over one fresh byte per
security-indexed layer, at `2^κ`, over the registered lattice assumptions. -/
sigaba problem GrowingBranchingPE : PredicateEncryption where
  Attr := (universeAt κ).Attr
  Msg := (universeAt κ).Msg
  Required := programs κ
  Pred := programs κ
  implementation := ?
  correctness.t := growth(2 ^ κ)
  attributeHiding.t := growth(2 ^ κ)
  cost setup enc keyGen dec := ?
  assumptions := ? ⊆ [circularRingLWE, ringLWE]
  oracles := ? ⊆ []

/-- The problem is the primitive the implementations' proofs use. -/
theorem primitive_eq : GrowingBranchingPE = primitive := rfl

end AdvancedEncryption.PE.BranchingProgram.Growing
