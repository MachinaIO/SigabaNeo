import PE.ExpLUT.PackedRow
import PE.ExpLUT.WideParams

/-!
# Sizes of the two families of digit tensors and of the complete wire payload

All counts are in ring elements. The two helper directions use the same
number of entries per position. The other ciphertext fields are included
in the full counts.
-/
noncomputable section

namespace AdvancedCryptography.ExpLUT.PublicRow
open SigabaNeo.Lattices Dim Wide

abbrev Sent (a b m j τ : ℕ) :=
  BCol (Fin m) τ ⊕ (Fin j × Col τ) ⊕ (Fin b × Position τ × Col τ) ⊕
  (Fin a × Col τ) ⊕ (Fin a × Position τ × Col τ) ⊕ Col τ ⊕ Unit

abbrev Published (a b m j τ : ℕ) :=
  (Fin 2 × BCol (Fin m) τ) ⊕ (Fin j × Fin 2 × Col τ) ⊕ (Fin a × Col τ) ⊕
  (Fin 2 × Col τ) ⊕ (Fin a × Position τ × Fin 2 × Col τ) ⊕
  (Fin b × Position τ × Fin 2 × Col τ) ⊕ Fin 2

variable (a b m j τ S κ : ℕ)

theorem sent_count :
    Fintype.card (Sent a b m j τ) =
      m + τ + 2 * τ * (j + a + 1) + 1 + (a + b) * (4 * τ ^ 3) := by
  simp only [Sent, BCol, Col, Position, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_unit]
  ring

theorem public_count :
    Fintype.card (Published a b m j τ) =
      2 * (m + τ) + 2 * τ * (2 * j + a + 2) + 2 + (a + b) * (8 * τ ^ 3) := by
  simp only [Published, BCol, Col, Position, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
  ring

theorem packed_wide_body :
    Fintype.card (Position (scheme S κ).τ × Col (scheme S κ).τ) =
      2048 * unit S κ ^ 3 := by
  rw [count]
  change 4 * (8 * unit S κ) ^ 3 = _
  ring

theorem combined_factor :
    Fintype.card (Dig (setting (dims S κ)).τ × Col (setting (dims S κ)).τ) =
      2 * widthBits S κ ^ 3 * Fintype.card (Position (scheme S κ).τ × Col (scheme S κ).τ) := by
  rw [packed_wide_body]
  change Fintype.card (Dig (dims S κ).K × Col (dims S κ).K) = _
  simp only [Dig, Col, Fintype.card_prod, Fintype.card_fin, bit_factorization, digitsPerRow]
  ring

end AdvancedCryptography.ExpLUT.PublicRow
