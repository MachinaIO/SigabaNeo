import PE.ExpLUT.RunStripeTransfers

/-! # Exporting the interleaved product to the outer transform -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

namespace StripeExport
open Schoolbook

/-- Flattening a ring update writes the corresponding coefficient interval. -/
theorem flat_update {D : Dims} (f z : Mem D) (base count : ℕ) :
    flat D (upd (pack D f) base count (pack D z)) =
      upd f (base * D.N) (count * D.N) z := by
  funext i
  by_cases h : base * D.N ≤ i ∧ i < base * D.N + count * D.N
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.1
    have hj := Nat.lt_of_add_lt_add_left h.2
    have hr := (Nat.div_lt_iff_lt_mul D.N_pos).mpr hj
    rw [upd_mid hj, flat, Nat.add_comm, Nat.add_mul_div_right _ _ D.N_pos,
      Nat.add_mul_mod_self_right, Nat.add_comm (j / D.N), upd_mid hr]
    exact congrFun (flat_pack (D := D) z) j
  · have hr : ¬(base ≤ i / D.N ∧ i / D.N < base + count) := by
      rwa [Nat.le_div_iff_mul_le D.N_pos, Nat.div_lt_iff_lt_mul D.N_pos, Nat.add_mul]
    simp only [flat, upd, ite_eq_right hr, ite_eq_right h]
    exact congrFun (flat_pack (D := D) f) i

end StripeExport

/-- Copy all eight result rings to x1 at ring 24, preserving ring 60 and other buffers. -/
theorem export_stripe (pk : PackSpec) : ExportSpec := by
  intro D κ S p a e s v σ f m _ _ _ _ H r hs hr
  have space : 24 + 8 ≤ RB.x1.len D κ := by
    have h := r.reserve
    rw [altLimit D κ] at h
    exact le_trans (by decide : 24 + 8 ≤ 64) (Nat.le_of_mul_le_mul_right h D.N_pos)
  have src := hs "PZ" (by decide)
  rw [pk (b := "PZ") (by decide)] at src
  have dst := hr RB.x1
  rw [storeX, Function.update_self] at dst
  have len : (Size.mul 8 "N").eval κ e = 8 * D.N := by simp [Size.eval, r.n]
  have off : (ix 24).eval κ e = 24 * D.N := by simp [ix, Index.eval, Size.eval, r.n]
  have start : (ptr "PZ").idx.eval κ e = 0 := by simp [ptr, Index.eval]
  let result := Schoolbook.pack D (s "PZ")
  have slice :
      ((rlist D.N D.K 8 result).toArray.toList.drop ((ptr "PZ").idx.eval κ e)).take
        ((Size.mul 8 "N").eval κ e) = rlist D.N D.K 8 result := by
    rw [List.toList_toArray, start, List.drop_zero, len, List.take_of_length_le (by simp)]
  have run := run_copy (explutCircuit S) κ H (d := ⟨RB.x1.name, ix 24⟩)
    (src := ptr "PZ") (c := .mul 8 "N") (env := e)
    src (by rw [start, len]; simp) dst (RB.buffer S .x1)
    (by rw [len]; exact le_size _ off space)
    (by rw [slice]; simpa [Size.eval, r.k] using rlist_D_lt D (n := 8) result)
  rw [slice] at run
  simp only [off, wr_rlist _ _ space] at run
  let rings := upd (Schoolbook.pack D f) 24 8 result
  refine ⟨_, Schoolbook.flat D rings, run, ?_, ?_⟩
  · simpa only [storeX, Schoolbook.pack_flat, Function.update_idem] using rep_put hr .x1 rings
  · have hg : Schoolbook.flat D rings = upd f (24 * D.N) (8 * D.N) (s "PZ") :=
      StripeExport.flat_update f (s "PZ") 24 8
    rw [hg]
    exact ⟨fun _ hi => upd_mid hi, upd_ge (by omega), fun _ hb => lookup_put_ne' _ _ _ _ hb⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
