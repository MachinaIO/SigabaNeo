import PE.ExpLUT.Component
import SigabaNeoStd.Circuit.Ops.BlockShapes

/-! # Output bounds of the layer table parser -/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Ops

section

variable (S b T M Wl : ℕ)

theorem outShape_TableParse : OutShape TableParse [S, b, T, M, Wl] := by
  intro xs cs
  simp only [Component.Shaped, TableParse, tableParse, par, List.getD_cons_succ, List.getD_cons_zero]
  split
  · cases T with
    | zero => simp [List.lookup_cons, Component.env, pt, Size.eval, TableParse, zeros]
    | succ t =>
      refine ⟨rfl, ?_⟩
      simp only [Component.Shaped, TableParse, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨⟨rfl, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simpa [List.lookup_cons, Component.env, pt, Size.eval] using Bool.toNat_lt _
      · simp [List.lookup_cons, Component.env, pt, Size.eval, List.length_flatMap, Nat.mul_comm]
      · intro y hy
        simp only [List.mem_flatMap, List.mem_map] at hy
        obtain ⟨i, -, u, -, rfl⟩ := hy
        simpa [List.lookup_cons, Component.env, pt, Size.eval] using Nat.mod_lt _ (Nat.two_pow_pos b)
      · simp [List.lookup_cons, Component.env, pt, Size.eval]
      · intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨i, -, rfl⟩ := hy
        simp only [Component.env, pt, Size.eval]
        split <;> simp
  · simp [List.lookup_cons, Component.env, pt, Size.eval, TableParse, zeros]

end

theorem TableParse.shaped : TableParse.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [S, b, T, M, Wl], _ => exact outShape_TableParse _ _ _ _ _ xs cs

end AdvancedCryptography.ExpLUT.Arch
