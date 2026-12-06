import PE.Impl.RingBTVW.Params.Family
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! # Polynomial bit lengths of the Ring-BTVW parameter family -/

namespace AdvancedEncryption.RingBTVW.Family

open Cslib

@[fun_prop] theorem scale_polynomial : PolynomiallyBounded scale :=
  PolynomiallyBounded.of_forall_le 2 1 (fun n => by simpa only [pow_one] using scale_le n)

@[fun_prop] theorem modulusBits_polynomial : PolynomiallyBounded modulusBits := by
  have h : modulusBits = fun n => 2^27 * (scale n)^2 := funext modulusBits_eq
  rw [h]
  fun_prop

@[fun_prop] theorem degree_polynomial : PolynomiallyBounded degree := by
  have h : degree = fun n => 2^36 * (scale n)^4 := funext degree_eq
  rw [h]
  fun_prop

@[fun_prop] theorem columns_polynomial : PolynomiallyBounded columns := by
  have h : columns = fun n => 2^65 * (scale n)^6 := funext columns_eq
  rw [h]
  fun_prop

@[fun_prop] theorem digits_polynomial : PolynomiallyBounded digits := by unfold digits; fun_prop
@[fun_prop] theorem floodBits_polynomial : PolynomiallyBounded floodBits := by unfold floodBits; fun_prop
@[fun_prop] theorem boxBits_polynomial : PolynomiallyBounded boxBits := by unfold boxBits; fun_prop

end AdvancedEncryption.RingBTVW.Family
