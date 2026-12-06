import PE.Impl.RingBTVW.Prog.Decode
import PE.Impl.RingBTVW.Params.FamilyPolynomial

/-! # Resource bounds of the two compiled decision Ring-LWE decoders -/

namespace AdvancedEncryption.RingBTVW.Family

open Cslib SigabaNeo SigabaNeo.Lattices.RingLWEWord AdvancedEncryption.RingBTVW.Prog

private theorem m3_eq (n : ℕ) : m3 (digits n) = 2 * digits n := by
  simp [m3, Fintype.card_prod]

private theorem m5_eq (n : ℕ) : m5 (digits n) (columns n) =
    columns n + (2*digits n + (2*digits n + 1)) := by
  simp [m5, Idx5, Fintype.card_sum, Fintype.card_prod]

@[fun_prop] theorem time_three : PolynomiallyBounded
    (fun n => (dec3M (degree n) (modulusBits n) (digits n)).time) := by
  apply PolynomiallyBounded.mono_of_le _ (fun n => time_dec3M_le)
  simp only [encLen, m3_eq]
  fun_prop

@[fun_prop] theorem time_five : PolynomiallyBounded
    (fun n => (dec5M (degree n) (modulusBits n) (digits n) (columns n)).time) := by
  apply PolynomiallyBounded.mono_of_le _ (fun n => time_dec5M_le (columns n))
  simp only [encLen, m5_eq]
  fun_prop

@[fun_prop] theorem states_three : PolynomiallyBounded
    (fun n => (dec3M (degree n) (modulusBits n) (digits n)).states) := by
  let b := fun n => modulusBits n + (2*m3 (digits n)*degree n*modulusBits n+1)
  apply PolynomiallyBounded.mono_of_le _ (fun n => states_dec3M_le (m := b n) ?_ ?_)
  · dsimp [b]; simp only [m3_eq]; fun_prop
  all_goals apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := b _)) <;> dsimp [b] <;> omega

@[fun_prop] theorem states_five : PolynomiallyBounded
    (fun n => (dec5M (degree n) (modulusBits n) (digits n) (columns n)).states) := by
  let b := fun n => modulusBits n + (2*m5 (digits n) (columns n)*degree n*modulusBits n+1)
  apply PolynomiallyBounded.mono_of_le _ (fun n => states_dec5M_le (columns n) (m := b n) ?_ ?_)
  · dsimp [b]; simp only [m5_eq]; fun_prop
  all_goals apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := b _)) <;> dsimp [b] <;> omega

end AdvancedEncryption.RingBTVW.Family
