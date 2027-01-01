import PE.ExpLUT.RunEncDefs

/-!
# Index lists for the words of `enc`

A list `E` of indices with a position map `pos` such that `E.map pos = range n` ("an index list
of length `n`") lets a list of `n` values computed position by position (`(range n).map h`) be
compared with a list built over `E` (`E.map f`): `map_range_idx`. The values at the positions are
read back with `getD_idx`. Index lists of the gadget columns (`cols_idx`), of the columns of `B`
(`bcols_idx`), of the helpers (`jhs_idx`) and of products (`prod_idx`).
-/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo.Encode

open SigabaNeo SigabaNeo.Lattices Dim

/-! ### Index lists -/

theorem fins_idx (n : ℕ) : (fins n).map Fin.val = List.range n := List.map_coe_finRange_eq_range

theorem cols_idx (K : ℕ) : (cols K).map colIdx = List.range (2 * K) := by
  rw [cols_eq]
  exact prod_idx (fins_idx 2) (fins_idx K) rfl

theorem bcols_idx (m K : ℕ) : (bcolsOf m K).map bIdx = List.range (m + K) := by
  rw [List.range_add, bcolsOf, List.map_append, List.map_map, List.map_map, ← fins_idx, ← fins_idx,
    List.map_map]
  rfl

theorem jhs_idx (D : Dims) : (jhs D).map jIdx = List.range (2 * D.b) := by
  rw [jhs_eq, Nat.mul_comm]
  exact prod_idx (fins_idx D.b) (fins_idx 2) rfl

theorem mem_cols {K : ℕ} (c : Col K) : c ∈ cols K := by
  rw [cols_eq]; exact List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

theorem mem_fins {n : ℕ} (i : Fin n) : i ∈ fins n := List.mem_finRange _

theorem mem_jhs {D : Dims} (k : Jh D) : k ∈ jhs D := by
  rw [jhs_eq]; exact List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

theorem mem_bcols {m K : ℕ} (c : BCol (Fin m) K) : c ∈ bcolsOf m K := by
  rcases c with w | c <;> simp [bcolsOf]

end AdvancedCryptography.ExpLUT.Arch.EncRun
