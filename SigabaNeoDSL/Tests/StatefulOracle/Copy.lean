import SigabaNeoDSL

namespace SigabaNeo.DSL.Tests.StatefulOracle

open SigabaNeo SigabaNeo.DSL Cslib

-- Stateless bodies use Unit internally. An unannotated reply is a word in games.
sigaba oracle Copy where
  public algorithm Echo (x : α) :=
    y ← PMF.pure x
    y
  game EchoBool :=
    w ← Echo true
    return w ≠ bits true
  property Same := Pr[EchoBool] ≤ 0

example (κ : ℕ) (w : Bits) : Copy.cost κ (0 : Fin 1) w = 0 := rfl

example (κ : ℕ) (w : Bits) : (Copy.model κ).step 0 w () = PMF.pure (w, ()) := by
  simp [Copy.model, DSL.StatefulOracle.encode, PMF.pure_map]

end SigabaNeo.DSL.Tests.StatefulOracle
