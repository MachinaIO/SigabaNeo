import SigabaNeoStd.Examples.RegevPKE.Correct
import SigabaNeoStd.Examples.RegevPKE.Cost
import SigabaNeoStd.Examples.RegevPKE.Overhead

/-!
# The Regev submission meets the one-bit problem

`goal` is the DSL's `Spec Regev`. It includes both requirements for every
implementation satisfying the random-oracle properties, followed by the
cost of every algorithm. The only premise is the registered decision problem
in the IND-CPA branch. Its registry check is `submission_valid`.
-/

namespace SigabaNeo.Examples.RegevPKE

/-- Discharge the complete submission goal, including the declared tight costs. -/
theorem solution : goal := by
  refine ⟨?_, costs⟩
  intro requirement premises I hI
  cases requirement
  · exact (correct_iff I).mpr (correctness hI)
  · have hp : premise.Holds := premises premise (List.mem_singleton_self _)
    exact (indcpa_iff I).mpr (CPA.secure Overhead.efficient hp hI)

/-- The result with the generated submission visible in its type. -/
theorem submission_spec : DSL.Spec Regev := solution

end SigabaNeo.Examples.RegevPKE
