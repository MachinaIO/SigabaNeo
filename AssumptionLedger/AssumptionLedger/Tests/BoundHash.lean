import SigabaNeoStd.AssumptionHash

/-! Regression tests for the v1 ledger's resource bound encoding. -/

namespace AssumptionLedger.Tests.BoundHash

open Lean SigabaNeo SigabaNeo.AssumptionHash

def polynomial (n : ℚ) (hn : 0 < n) : Option (Size .bound) :=
  some (Size.polynomial n hn)

def explicitBound (n : ℚ) (hn : 0 < n) : Option (Size .bound) :=
  some (.exponential n 0 1 hn (Or.inr ⟨rfl, by decide⟩))

def doubled (n : ℚ) (hn : 0 < n) : Option (Size .bound) :=
  some (Size.polynomial (n + n) (add_pos hn hn))

def fields (b : Size .bound) := (b.c, b.d, b.e)

-- Reference values from the v1 encoder at 0e8f7d15, using the explicit constructor
-- and the same three projections. No production code depends on these digests.
run_meta do
  let v1 := fun decl => hashExpr (mkConst decl) (ledgerV1 := true)
  let poly ← v1 ``polynomial
  unless poly == "6b577915d04601cc" && (← v1 ``fields) == "28090d6bc0c1ac2d" do
    throwError "the v1 resource bound encoding changed"
  unless (← v1 ``explicitBound) == poly do
    throwError "the expanded polynomial bound has a different v1 encoding"
  if (← v1 ``doubled) == poly then
    throwError "the v1 encoding lost the bound coefficient"
  if (← hashExpr (mkConst ``fields)) == (← v1 ``fields) then
    throwError "the default encoder unexpectedly used the v1 ledger symbols"

end AssumptionLedger.Tests.BoundHash
