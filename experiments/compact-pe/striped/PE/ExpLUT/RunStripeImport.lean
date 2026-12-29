import PE.ExpLUT.RunStripeTransfers

/-! # Importing an eight-ring block from x1 into the stripe bank -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo.Circuit Dim Grid

namespace StripeImport

/-- Shifting the coefficient input by whole rings shifts the packed ring index. -/
private theorem pack_shift {D : Dims} (f : Mem D) (base : ℕ) :
    (fun r => Schoolbook.pack D f (base + r)) =
      Schoolbook.pack D (fun i => f (base * D.N + i)) := by
  funext r
  simp only [Schoolbook.pack, Nat.add_mul, Nat.add_assoc]

end StripeImport

/-- The copy fills the selected input buffer and preserves every non-scratch lookup. -/
theorem import_stripe (pk : PackSpec) : ImportSpec := by
  intro D κ S p a e s v σ f b base m _ _ _ _ H hbuf ready hb hbase hs hr t
  have hpack : b ∈ ["PX","PY","PZ"] := List.mem_append_left ["PZ"] hb
  have hscratch : b ∈ scratchNames := List.mem_append_left (["table"] ++ localNames) hpack
  have hlen : (bytes a s b).size = 8 * D.N := by rw [pk hpack, size_rb]

  have hbound : base + 8 ≤ RB.x1.len D κ := by
    have h := ready.reserve
    rw [altLimit D κ] at h
    have h64 : 64 ≤ RB.x1.len D κ := Nat.le_of_mul_le_mul_right h D.N_pos
    omega
  have hx := hr .x1
  rw [storeX, Function.update_self] at hx
  have hi : (ix base).eval κ e = base * D.N := by simp [ix, Index.eval, Size.eval, ready.n]
  have hn : Size.eval κ e (.mul 8 "N") = 8 * D.N := by simp [Size.eval, ready.n]
  have hz : (ptr b).idx.eval κ e = 0 := by simp [ptr, Index.eval]
  have slice : ((rlist D.N D.K (RB.x1.len D κ) (Schoolbook.pack D f)).toArray.toList.drop
      ((ix base).eval κ e)).take (Size.eval κ e (.mul 8 "N")) =
      rlist D.N D.K 8 (Schoolbook.pack D (t b)) := by
    rw [List.toList_toArray, hi, hn, take_drop_rlist _ hbound, StripeImport.pack_shift]
    simp only [t, Function.update_self]

  have run := run_copy (explutCircuit S) κ H (env := e) (d := ptr b)
    (src := ⟨RB.x1.name, ix base⟩) (c := .mul 8 "N") hx
    (by rw [hn]; exact le_size _ hi hbound) (hs b hscratch) (hbuf b hscratch)
    (by rw [hz, hn, zero_add, hlen])
    (by
      rw [slice]
      simpa only [Size.eval, ready.k] using rlist_D_lt D (n := 8) (Schoolbook.pack D (t b)))
  rw [slice, hz, wr_all _ _ (by rw [length_rlistE, hlen]), ← pk (a := a) (s := t) hpack] at run

  refine ⟨v.put b (bytes a t b), run, ?_, ?_⟩
  · intro c hc
    by_cases h : c = b
    · subst c
      exact lookup_put_self' _ _ _ (by rw [hs b hscratch]; rfl)
    · rw [lookup_put_ne' _ _ _ _ h, hs c hc]
      simp only [bytes, t, Function.update_of_ne h]
  · intro c hc
    exact lookup_put_ne' _ _ _ _ (fun h => hc (h.symm ▸ hscratch))

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
