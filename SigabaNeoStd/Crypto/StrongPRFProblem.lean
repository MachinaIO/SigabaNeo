import SigabaNeoStd.Primitives.StrongPRF

namespace SigabaNeo.Crypto

open SigabaNeo.DSL SigabaNeo.Primitives

/-- The oracle-free strong PRF problem at the key-search scale. -/
noncomputable def StrongPRFProblem (ℓ_in ℓ_out : ℕ → ℕ) : Primitive :=
  StrongPRF ℓ_in ℓ_out (growth(2 ^ κ)) []

end SigabaNeo.Crypto
