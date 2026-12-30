import AssumptionLedger
import AssumptionLedger.Tests.RingLWEEligible
import AssumptionLedger.Tests.RingLWEOverclaiming
import AssumptionLedger.Tests.OpaqueRingLWEEligible
import AssumptionLedger.Tests.OpaqueRingLWEOverclaiming
import AssumptionLedger.Tests.OpaqueRingLWETied
import AssumptionLedger.Tests.PolyModRingLWEEligible
import AssumptionLedger.Tests.FixedRegimeRingLWEEligible

/-!
# Regression tests for `AssumptionLedger`

Checks:
1. All lattice cost regimes (`secretGuessCost`, `bkzClassicalCost`, `bkzQuantumCost`,
   `aroraGeCost`, `bkwCost`), domain guards against under-sampled / wrap-around / large-modulus
   profiles, and `min` selection across `provedStrength` and `effectiveStrength`.
2. `sigaba problem` declarations over frozen lattice regimes in all three modes (unrestricted
   `RingLWE`, predicate-restricted `RingLWE where (·.PolyModulus)`, and fixed
   `RingLWE (regime := standardRingRegime)`) with **no** `strength` clause, and canonical
   definition-hash invariance matching `AssumptionLedger`.
3. `EligibleAt` and `#assumption_ledger_check_submission` accepting premises within
   `effectiveStrength` and rejecting premises that exceed `effectiveStrength` (or tie at an
   unresolved opaque leading constant), including regimes parameterized by `opaque` constants.
-/

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL
open SigabaNeo.Lattices SigabaNeo.Lattices.Regimes
open AssumptionLedger AssumptionLedger.Attacks.Unconditional

-- Unconditional provedStrength (`4 * κ`) vs conditional effectiveStrength (`53/100 * κ^{1/2} log₂ κ`):
example : ringLWESearchLedger.proved standardRingRegime =
    (Size.exponential 4 1 0 (by norm_num) (Or.inl (by norm_num)) : WithTop (Size .bound)) := by
  decide +kernel

example : ringLWESearchLedger.effective standardRingRegime =
    (Size.exponential (53 / 100) (1 / 2) 1 (by norm_num) (Or.inl (by norm_num)) : WithTop (Size .bound)) := by
  decide +kernel

example : ringLWEDecisionLedger.effective standardRingRegime =
    (Size.exponential (53 / 100) (1 / 2) 1 (by norm_num) (Or.inl (by norm_num)) : WithTop (Size .bound)) := by
  decide +kernel

-- `PolyModulus` predicate distinguishes polynomial-modulus regimes from subexponential ones:
example : polyModRingRegime.PolyModulus := by decide +kernel
example : ¬ standardRingRegime.PolyModulus := by decide +kernel
example : ∃ C : ℕ, ∀ᶠ κ in Filter.atTop, polyModRingRegime.q κ ≤ κ ^ C :=
  polyModRingRegime.fits.eventually_q_le_pow_of_polyModulus
    (fun κ => le_trans (by decide : 1 ≤ 2) (polyModRingRegime.q_ge κ))
    (by decide +kernel)

-- Polynomial-modulus Regev LWE (`log₂ q = log₂(q/σ) = 2 log₂ κ`) gets true exponential `(d = 1, e = 0)`:
example : bkzQuantumCost polyModulusRegevProfile =
    some (Size.exponential (53 / 200) 1 0 (by norm_num) (Or.inl (by norm_num))) := by
  decide +kernel

-- Sub-quadratic polynomial-modulus LWE (`log₂ q = log₂(q/σ) = (1/50) log₂ κ`) clamps at full-block
-- SVP `(53 / 200) · κ` instead of inflating by `1 / α`:
example : bkzQuantumCost subQuadraticPolyModulusProfile =
    some (Size.exponential (53 / 200) 1 0 (by norm_num) (Or.inl (by norm_num))) := by
  decide +kernel

-- Decaying `logRatio` (`d = 0, e = -1, lo = 3`) is rejected (`none`) rather than misclassified as LLL:
example : bkzClassicalCost decayingRatioWrapProfile = none := by decide +kernel
example : bkzQuantumCost decayingRatioWrapProfile = none := by decide +kernel

-- Constant-ratio BKW profile (`q = 8, η = 2, log₂(q/σ) = 3`) clamps at full-block SVP (`d_emb = β`):
example : bkzQuantumCost bkwProfile =
    some (Size.exponential (159 / 190) 1 0 (by norm_num) (Or.inl (by norm_num))) := by
  decide +kernel

-- Overstretched-modulus Ring-LWE (`log₂ q ≈ κ^2` on `N ≈ κ`) reduces to polynomial LLL `(13, 0, 1)`
-- rather than `none`, preventing `SearchRingLWE` from falling back to `secretGuessCost = 4 * κ`:
example : ringLWESearchLedger.effective overstretchedRingRegime =
    (Size.polynomial 13 (by norm_num) : WithTop (Size .bound)) := by
  decide +kernel

example : ¬ EligibleAt (ringLWESearchLedger.effective overstretchedRingRegime)
    Subst.identity growth(2 ^ (3 * κ)) := by
  decide +kernel

-- Sample-dominated BKZ regime (`logSamples = (3/4, 0)` > `(1/2, 1)`) takes `gIn` instead of `none`:
example : aroraGeCost sampleDominatedBkzProfile = none := by decide +kernel
example : bkwCost sampleDominatedBkzProfile = none := by decide +kernel
example : bkzQuantumCost sampleDominatedBkzProfile =
    some (Size.exponential 2 (3 / 4) 0 (by norm_num) (Or.inl (by norm_num))) := by
  decide +kernel

-- `effectiveStrength` is strictly below `provedStrength` on `standardRingRegime`:
example : ringLWESearchLedger.effective standardRingRegime <
    ringLWESearchLedger.proved standardRingRegime := by
  decide +kernel

example : aroraGeCost aroraGeProfile =
    some (Size.polynomial 17 (by norm_num)) := by
  decide +kernel

example : optToWithTop (aroraGeCost aroraGeProfile) <
    optToWithTop (bkzQuantumCost aroraGeProfile) := by
  decide +kernel

example : aroraGeCost bkwProfile = none := by
  decide +kernel

example : bkwCost bkwProfile =
    some (Size.exponential 20 1 (-1) (by norm_num) (Or.inl (by norm_num))) := by
  decide +kernel

example : optToWithTop (bkwCost bkwProfile) <
    optToWithTop (bkzQuantumCost bkwProfile) := by
  decide +kernel

-- Domain soundness checks on degenerate / large-modulus profiles:
example : bkzClassicalCost twoSampleSubexpProfile = none := by decide +kernel
example : bkzQuantumCost twoSampleSubexpProfile = none := by decide +kernel
example : aroraGeCost twoSampleSubexpProfile = none := by decide +kernel
example : bkwCost twoSampleSubexpProfile = none := by decide +kernel

example : bkzClassicalCost tinyModulusWrapProfile = none := by decide +kernel
example : bkzQuantumCost tinyModulusWrapProfile = none := by decide +kernel
example : aroraGeCost tinyModulusWrapProfile = none := by decide +kernel
example : bkwCost tinyModulusWrapProfile = none := by decide +kernel

example : aroraGeCost hugeModulusAroraProfile =
    some (Size.polynomial 95 (by norm_num)) := by
  decide +kernel

example : aroraGeCost compositeFactorialConstProfile = none := by decide +kernel
example : aroraGeCost compositeFactorialGrowingProfile = none := by decide +kernel

example : EligibleAt (ringLWEDecisionLedger.effective standardRingRegime)
    Subst.identity growth(2 ^ (κ ^ (1 / 3))) := by
  decide +kernel

example : ¬ EligibleAt (ringLWEDecisionLedger.effective standardRingRegime)
    Subst.identity growth(2 ^ (2 * κ)) := by
  decide +kernel

example : EligibleAt (ringLWEDecisionLedger.effective opaqueScaleRegime)
    Subst.identity growth(2 ^ (κ ^ (1 / 3))) := by
  refine (ringLWEDecisionLedger.eligibleAt_effective_iff_bool _ _ _).mpr ?_
  dsimp only [LedgerAssumption.effectiveCoversB, entriesCoverB, entryCoversB,
    ringLWEDecisionLedger, ringLWEDecisionEntries, List.any, List.all,
    opaqueScaleRegime, opaqueScaleProfile, standardProfile, Subst.identity]
  norm_num [bkzClassicalCost, bkzQuantumCost, bkzSieveCost, bkzSamplesOk, bandCoversMono,
    bkzBetaScale, growthMax, aroraGeCost, bkwCost, Size.covers]

example : ¬ EligibleAt (ringLWEDecisionLedger.effective opaqueScaleRegime)
    Subst.identity growth(2 ^ (2 * κ)) := by
  refine mt (ringLWEDecisionLedger.eligibleAt_effective_iff_bool _ _ _).mp ?_
  dsimp only [LedgerAssumption.effectiveCoversB, entriesCoverB, entryCoversB,
    ringLWEDecisionLedger, ringLWEDecisionEntries, List.any, List.all,
    opaqueScaleRegime, opaqueScaleProfile, standardProfile, Subst.identity]
  norm_num [bkzClassicalCost, bkzQuantumCost, bkzSieveCost, bkzSamplesOk, bandCoversMono,
    bkzBetaScale, growthMax, aroraGeCost, bkwCost, Size.covers]

#assumption_ledger_report
#assumption_ledger_check_submission RingLWEEligible
#assumption_ledger_check_submission RingLWEOverclaiming
#assumption_ledger_check_submission OpaqueRingLWEEligible
#assumption_ledger_check_submission OpaqueRingLWEOverclaiming
#assumption_ledger_check_submission OpaqueRingLWETied
#assumption_ledger_check_submission PolyModRingLWEEligible
#assumption_ledger_check_submission FixedRegimeRingLWEEligible

end AssumptionLedger.Tests
