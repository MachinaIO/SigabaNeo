import SigabaNeoStd.Circuit.Ops.Blocks
import SigabaNeoStd.Circuit.Ops.Shapes

/-! # Output shapes for block and tuple components -/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit

section

variable (n m W j neg w c M Wl L x : ℕ)

theorem outShape_Mask : OutShape Mask [n, w] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by simp only [Mask, Component.env, pt, Size.eval, par]; split <;> simp [zeros])
    (fun _ _ y hy => by
      simp only [Mask, Component.env, pt, Size.eval, par] at hy ⊢
      split at hy
      · simp only [zeros, List.mem_replicate] at hy
        rw [hy.2]; exact Nat.two_pow_pos _
      · simp only [List.mem_map] at hy
        obtain ⟨z, -, rfl⟩ := hy
        simpa [List.lookup_cons, Component.env, pt, Size.eval, par, Mask] using Nat.mod_lt _ (Nat.two_pow_pos w))

theorem outShape_RotBlocks : OutShape RotBlocks [W, m, w, c, neg] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by
      have : ∀ i ∈ List.range W,
          min m (W * m - (i + W - expOf W c neg % W) % W * m) = m := by
        intro i hi
        have hW : 0 < W := by have := List.mem_range.mp hi; omega
        have hlt := Nat.mod_lt (i + W - expOf W c neg % W) hW
        have : ((i + W - expOf W c neg % W) % W + 1) * m ≤ W * m :=
          Nat.mul_le_mul_right m hlt
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      simp only [RotBlocks, Component.env, pt, Size.eval, par, List.length_flatMap, List.length_map,
        List.length_take, List.length_drop, length_fit, List.getD_cons_succ, List.getD_cons_zero,
        List.zip_cons_cons, List.zip_nil_left, List.lookup_cons]
      simp only [show ("W" == "W") = true from rfl, show ("m" == "W") = false from rfl,
        show ("m" == "m") = true from rfl]
      rw [List.map_congr_left this]
      simp [Nat.mul_comm])
    (fun _ _ y hy => by
      simp only [RotBlocks, List.mem_flatMap, List.mem_map] at hy
      obtain ⟨i, -, z, -, rfl⟩ := hy
      simpa [List.lookup_cons, Component.env, pt, Size.eval, par, RotBlocks] using Nat.mod_lt _ (Nat.two_pow_pos w))

theorem outShape_Field : OutShape Field [L, Wl, n, j, M, x] := by
  intro xs cs
  simp only [Component.Shaped, Field]
  split
  · refine ⟨rfl, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.mem_singleton]
    refine ⟨⟨by simp [List.lookup_cons, Component.env, pt, Size.eval, par], ?_⟩,
      ⟨by simp [List.lookup_cons, Component.env, pt, Size.eval], ?_⟩,
      ⟨by simp [List.lookup_cons, Component.env, pt, Size.eval], by simp [List.lookup_cons, Component.env, pt, Size.eval]⟩⟩
    · intro y hy
      have := all_fit (b := 2) (by norm_num) (fun z hz => lt_of_mem_bitsToNats hz) y hy
      simpa [List.lookup_cons, Component.env, pt, Size.eval] using this
    · simpa [List.lookup_cons, Component.env, pt, Size.eval, par] using Nat.mod_lt _ (Nat.two_pow_pos Wl)
  · refine ⟨rfl, ?_⟩
    simp [List.lookup_cons, Component.env, pt, Size.eval, par, zeros]

end

theorem Mask.shaped : Mask.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ => exact outShape_Mask _ _ xs cs

theorem RotBlocks.shaped : RotBlocks.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [W, m, w, c, neg], _ => exact outShape_RotBlocks _ _ _ _ _ xs cs

theorem Field.shaped : Field.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [L, Wl, n, j, M, x], _ => exact outShape_Field _ _ _ _ _ _ xs cs

end SigabaNeo.Circuit.Ops
