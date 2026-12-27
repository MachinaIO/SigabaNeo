import PE.GrowingBranchingProgram
import SigabaNeoStd.Lattices.CircularRingLWE
import SigabaNeoStd.Lattices.Schedules

/-! # Predicate encryption for growing branching programs

The width is a positive constant, common to all layers and sizes. The program reads
one fresh byte per layer. The submission uses the canonical transition-table encoding.
The problem names the two frozen lattice assumption families (`CircularRingLWE` over
`CircularRingLWESchedule` and `RingLWE` over `RingLWESchedule`) without fixing a problem-local
`strength` bound. The submission states the strength it assumes. Eligibility requires separate review.
-/

namespace AdvancedCryptography.PE.BranchingProgram.Growing

open SigabaNeo.Primitives

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices
open SigabaNeo.Lattices.Schedules (CircularRingLWESchedule RingLWESchedule)

/-- Correctness and attribute hiding at `2^κ` for the required programs. -/
sigaba problem GrowingBranchingPE : PredicateEncryption where
  Attr := (univ κ).Attr
  Msg := (univ κ).Msg
  Pred := BranchingPrograms width width_pos κ
  implementation := ?
  correctness.t := growth(2 ^ κ)
  attributeHiding.t := growth(2 ^ κ)
  assumptions
    circularRingLWE (θ : CircularRingLWESchedule) := CircularRingLWE
      p := θ.params κ
    ringLWE (θ : RingLWESchedule) := RingLWE
      p := θ.params κ

/-! The games of the two families match the frozen definitions in `SigabaNeoStd.Lattices.Schedules`. -/

example (θ : CircularRingLWESchedule) (n : ℕ) :
    (GrowingBranchingPE.assumptions 0).problem θ n = (CircularRingLWE (θ.params n)).problem :=
  rfl

example (θ : RingLWESchedule) (n : ℕ) :
    (GrowingBranchingPE.assumptions 1).problem θ n = (RingLWE (θ.params n)).problem :=
  rfl

end AdvancedCryptography.PE.BranchingProgram.Growing
