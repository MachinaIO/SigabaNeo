import SigabaNeoStd.Circuit.OutputShape
import SigabaNeoStd.Circuit.Ops.Basic

/-! # Output counts and bit widths of the shared operations -/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit

private theorem fitBits (n : ℕ) (bs : List Bool) : ∀ y ∈ fit n (bitsToNats bs), y < 2 :=
  all_fit (by decide) fun _ h => lt_of_mem_bitsToNats h

private theorem bitFits (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide

attribute [local simp] bitFits

theorem Uniform.shaped : Uniform.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ =>
    simp [Component.Shaped, Uniform, Component.env, pt, par, Size.eval, List.lookup]

section

variable (n w c : ℕ)

theorem outShape_Pack : OutShape Pack [n, w] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Pack, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [Pack, Component.env, pt, Size.eval, par, List.lookup_cons] using lt_of_mem_chunks hy)

theorem outShape_Unpack : OutShape Unpack [n, w] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Unpack, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by
      simp only [Unpack, Component.env, pt, Size.eval, par, List.lookup_cons] at hy ⊢
      exact all_fit (by norm_num) (fun z hz => by simpa using lt_of_mem_bitsToNats hz) y hy)

theorem outShape_Frame : OutShape Frame [n] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Frame, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [Frame, Component.env, pt, Size.eval, par, List.lookup_cons] using lt_of_mem_bitsToNats hy)

theorem outShape_Const : OutShape Const [w, c] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Const, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by
      simp only [Const, List.mem_singleton] at hy
      subst hy
      simpa [List.lookup_cons, Component.env, pt, Size.eval, par, Const] using Nat.mod_lt _ (Nat.two_pow_pos w))

end

theorem Pack.shaped : Pack.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ => exact outShape_Pack _ _ xs cs

theorem Unpack.shaped : Unpack.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ => exact outShape_Unpack _ _ xs cs

theorem Frame.shaped : Frame.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n], _ => exact outShape_Frame _ xs cs

theorem Const.shaped : Const.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [w, c], _ => exact outShape_Const _ _ xs cs

theorem PortRead.shaped : PortRead.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [c, w, h, L, W], _ =>
    simp [Component.Shaped, PortRead, Component.env, pt, par, Size.eval, List.lookup]
    exact fun _ hy => Nat.le_of_lt_succ (fitBits _ _ _ hy)

theorem PortWrite.shaped : PortWrite.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [c, w, L, W], _ =>
    simp [Component.Shaped, PortWrite, Component.env, pt, par, Size.eval, List.lookup]

theorem LenRegion.shaped : LenRegion.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [c, w, W], _ =>
    simp [Component.Shaped, LenRegion, Component.env, pt, par, Size.eval, List.lookup]
    intro i _
    split <;> simp

theorem QueryRead.shaped : QueryRead.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [c, w, h, v, L, W], _ =>
    simp [Component.Shaped, QueryRead, Component.env, pt, par, Size.eval, List.lookup]
    exact fun _ hy => Nat.le_of_lt_succ (fitBits _ _ _ hy)

theorem Lt.shaped : Lt.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [W], _ =>
    simp [Component.Shaped, Lt, pt, Size.eval]

theorem EqW.shaped : EqW.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [W], _ =>
    simp [Component.Shaped, EqW, pt, Size.eval]

theorem KeyEq.shaped : KeyEq.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [L, W], _ =>
    simp [Component.Shaped, KeyEq, pt, par, Size.eval]

theorem And.shaped : And.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [], _ =>
    simp [Component.Shaped, And, pt, Size.eval]

theorem Or.shaped : Or.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [], _ =>
    simp [Component.Shaped, Or, pt, Size.eval]

theorem AndNot.shaped : AndNot.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [], _ =>
    simp [Component.Shaped, AndNot, pt, Size.eval]

theorem Mux.shaped : Mux.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ =>
    have h := hx.2.1
    obtain ⟨hlen, hsh⟩ := h
    match xs, hlen with
    | [c, a, b], _ =>
      simp [Mux, Component.env, pt, Size.eval, List.lookup] at hsh
      simp [Component.Shaped, Mux, Component.env, pt, Size.eval, List.lookup, par, port,
        fit_of_length hsh.2.1.1, fit_of_length hsh.2.2.1]
      split <;> simp_all

theorem Inc.shaped : Inc.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [W], _ =>
    simp [Component.Shaped, Inc, Component.env, pt, par, Size.eval]

end SigabaNeo.Circuit.Ops
