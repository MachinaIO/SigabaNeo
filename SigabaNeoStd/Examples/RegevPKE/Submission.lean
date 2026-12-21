import SigabaNeoStd.Examples.RegevPKE.Machines

/-! # A Regev submission using the registered LWE game and the standard random oracle -/

namespace SigabaNeo.Examples.RegevPKE
open SigabaNeo.DSL SigabaNeo.Foundations

/-- Only IND-CPA depends on the decision assumption. The cost entries describe
the clocks of these particular tape machines, including the transition tables. -/
sigaba submission Regev : BitPKE where
  PK SK CT := Bits
  implementation := impl
  cost
    KeyGen := growth(κ ^ 54)
    Enc    := growth(κ ^ 54)
    Dec    := growth(κ ^ 27)
  oracles := [RandomOracle matrixBits]
  Correct assumes nothing
  INDCPA assumes DecisionLWE at size κ with growth(2 ^ (32 * κ))

theorem submission_valid : Regev.Valid (Registry.initial BitPKE.assumptions) := by
  intro i d hd
  cases i
  · exact (List.not_mem_nil hd).elim
  · obtain rfl : d = premise := List.mem_singleton.mp hd
    exact premise_valid

def goal : Prop := DSL.Spec Regev

end SigabaNeo.Examples.RegevPKE
