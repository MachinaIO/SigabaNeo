import FE

/-! A class with quartic description length for the FE tests. -/

namespace AdvancedCryptography.Tests.FunctionalEncryption

open SigabaNeo SigabaNeo.DSL SigabaNeo.Primitives

def width (k : ℕ) : ℕ := ((k + 2) ^ 2) ^ 2 - 1

-- A description selects either the identity or the constant false function.
def functions (k : ℕ) : FunctionClass Bool Bool where
  Desc := BitVec (width k)
  eval f x := f.getLsbD 0 && x

noncomputable def half : Set.Ico (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩

end AdvancedCryptography.Tests.FunctionalEncryption
