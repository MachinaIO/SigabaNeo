import PE.Impl.ExpLUT.Asymptotic.Parameters
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! # Polynomial growth of the ExpLUT lattice dimensions -/

namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib Prog

@[fun_prop] theorem polynomial_degree : PolynomiallyBounded (fun n => (dims n).N) :=
  .mono_of_le (g := fun n => 2^24 * (n+1)^2) (by fun_prop) ring_degree_upper

@[fun_prop] theorem polynomial_modulusBits : PolynomiallyBounded (fun n => (dims n).K) := by
  change PolynomiallyBounded (fun n => 65536*(n+1))
  fun_prop

@[fun_prop] theorem polynomial_columns : PolynomiallyBounded (fun n => (dims n).mb) := by
  change PolynomiallyBounded (fun n => 3 * ((dims n).N*(dims n).K)+408*(n+1))
  fun_prop

/-- Close arithmetic bounds without reducing the parameterized machine terms at the leaves. -/
syntax "exp_poly" : tactic
macro_rules
  | `(tactic| exp_poly) => `(tactic| first
  | with_reducible assumption
  | with_reducible exact polynomial_degree
  | with_reducible exact polynomial_modulusBits
  | with_reducible exact polynomial_columns
  | with_reducible exact Cslib.PolynomiallyBounded.const _
  | with_reducible apply Cslib.PolynomiallyBounded.add <;> exp_poly
  | with_reducible apply Cslib.PolynomiallyBounded.mul <;> exp_poly
  | with_reducible apply Cslib.PolynomiallyBounded.pow <;> exp_poly
  | with_reducible apply Cslib.PolynomiallyBounded.max <;> exp_poly
  | with_reducible apply Cslib.PolynomiallyBounded.tsub <;> exp_poly)

end AdvancedEncryption.ExpLUT.Asymptotic
