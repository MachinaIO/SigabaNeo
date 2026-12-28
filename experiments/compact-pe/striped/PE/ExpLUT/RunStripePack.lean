import PE.ExpLUT.RunStripeTransfers

/-! # Packing the eight rings of a stripe buffer -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

/-- The three transfer buffers store exactly the canonical words of eight rings. -/
theorem pack_stripe : PackSpec := by
  intro D a s b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  have hcap : cap D a b = 8 * D.N := ite_eq_left hb
  rw [Schoolbook.flatten (D := D), Schoolbook.flat_pack, Schoolbook.scalar_list (D := D)]
  apply Array.ext
  · simp [hcap]
  intro i hi hi'
  simp [bytes, Nat.mod_eq_of_lt (word_bound (s b i))]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
