import PE.ExpLUT.WideDigits

/-!
# Exact dimensions of the wide-digit track

Set h to the logarithmic factor already present in the modulus bit length.
This avoids rounding and, in particular, any extra high zero columns.
-/
noncomputable section
namespace AdvancedCryptography.ExpLUT.Wide
open SigabaNeo.Lattices Cslib Dim

variable (S κ : ℕ)

def widthBits := logUnit S κ
def digitsPerRow := 8 * unit S κ

theorem bit_factorization :
    (dims S κ).K = widthBits S κ * digitsPerRow S κ := by
  change 8 * (unit S κ * logUnit S κ) = logUnit S κ * (8 * unit S κ)
  ring

def scheme := instanceOf (dims S κ) (bit_factorization S κ).le

theorem exact_columns : Fintype.card (Col (scheme S κ).τ) = 16 * unit S κ := by
  rw [scheme, columns, digitsPerRow]; ring

theorem exact_payload :
    Fintype.card (Dig (scheme S κ).τ × Col (scheme S κ).τ) = 4096 * unit S κ ^ 3 := by
  rw [scheme, payload, digitsPerRow]; ring

theorem width_bits_lb : 16 ≤ widthBits S κ := by unfold widthBits logUnit; omega

theorem strict_columns :
    Fintype.card (Col (scheme S κ).τ) < Fintype.card (Col (setting (dims S κ)).τ) := by
  have h := (factors (dims S κ) (bit_factorization S κ)).1
  change Fintype.card (Col (setting (dims S κ)).τ) =
    widthBits S κ * Fintype.card (Col (scheme S κ).τ) at h
  rw [h, exact_columns]
  have := sixteen_le_unit S κ
  exact lt_mul_of_one_lt_left (by omega) (by have := width_bits_lb S κ; omega)

theorem binary_row_lt (i : Fin (digitsPerRow S κ)) :
    widthBits S κ * i.val < (dims S κ).K := by
  rw [bit_factorization]
  exact Nat.mul_lt_mul_of_pos_left i.isLt (by have := width_bits_lb S κ; omega)

def binaryRow : Fin (digitsPerRow S κ) ↪ Fin (dims S κ).K where
  toFun i := ⟨_, binary_row_lt S κ i⟩
  inj' := by
    intro a b e
    exact Fin.ext (Nat.mul_left_cancel (by have := width_bits_lb S κ; omega :
      0 < widthBits S κ) (congrArg Fin.val e))

theorem same_generator (i : Fin (digitsPerRow S κ)) :
    (scheme S κ).D.g i = (setting (dims S κ)).D.g (binaryRow S κ i) := by
  change algebraMap (ZMod (dims S κ).q) (Rg (dims S κ)) ((2 ^ widthBits S κ) ^ i.val) =
    algebraMap _ _ (2 ^ (widthBits S κ * i.val))
  rw [pow_mul]

theorem digit_bound (x : Rg (dims S κ)) (i : Fin (scheme S κ).τ) :
    cnorm ((scheme S κ).D.d x i) ≤ 2 ^ widthBits S κ - 1 :=
  window_small (widthBits S κ) x i.val

end AdvancedCryptography.ExpLUT.Wide
