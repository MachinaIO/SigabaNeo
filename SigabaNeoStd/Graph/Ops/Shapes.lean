import SigabaNeoStd.Graph.Ops.Basic

/-! # Output counts and bit widths of the shared operations -/

namespace SigabaNeo.Graph.Ops

open SigabaNeo.Graph

private theorem fitBits (n : ℕ) (bs : List Bool) : ∀ y ∈ fit n (bitsToNats bs), y < 2 :=
  all_fit (by decide) fun _ h => lt_of_mem_bitsToNats h

private theorem bitFits (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide

attribute [local simp] bitFits

theorem Uniform.shaped : Uniform.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ =>
    simp [IR.Shaped, Uniform, IR.env, pt, par, Size.eval, List.lookup]

theorem Pack.shaped : Pack.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ =>
    simp [IR.Shaped, Pack, IR.env, pt, par, Size.eval, List.lookup]

theorem Unpack.shaped : Unpack.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ =>
    simp [IR.Shaped, Unpack, IR.env, pt, par, Size.eval, List.lookup]
    exact fun _ hy => Nat.le_of_lt_succ (fitBits _ _ _ hy)

theorem Frame.shaped : Frame.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n], _ =>
    simp [IR.Shaped, Frame, IR.env, pt, par, Size.eval]
    exact fun _ hy => Nat.le_of_lt_succ (lt_of_mem_bitsToNats hy)

theorem Const.shaped : Const.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [w, c], _ =>
    simp [IR.Shaped, Const, IR.env, pt, par, Size.eval]

theorem PortRead.shaped : PortRead.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [c, w, h, L, W], _ =>
    simp [IR.Shaped, PortRead, IR.env, pt, par, Size.eval, List.lookup]
    exact fun _ hy => Nat.le_of_lt_succ (fitBits _ _ _ hy)

theorem PortWrite.shaped : PortWrite.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [c, w, L, W], _ =>
    simp [IR.Shaped, PortWrite, IR.env, pt, par, Size.eval, List.lookup]

theorem LenRegion.shaped : LenRegion.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [c, w, W], _ =>
    simp [IR.Shaped, LenRegion, IR.env, pt, par, Size.eval, List.lookup]
    intro i _
    split <;> simp

theorem QueryRead.shaped : QueryRead.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [c, w, h, v, L, W], _ =>
    simp [IR.Shaped, QueryRead, IR.env, pt, par, Size.eval, List.lookup]
    exact fun _ hy => Nat.le_of_lt_succ (fitBits _ _ _ hy)

theorem Lt.shaped : Lt.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [W], _ =>
    simp [IR.Shaped, Lt, pt, Size.eval]

theorem EqW.shaped : EqW.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [W], _ =>
    simp [IR.Shaped, EqW, pt, Size.eval]

theorem KeyEq.shaped : KeyEq.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [L, W], _ =>
    simp [IR.Shaped, KeyEq, pt, par, Size.eval]

theorem And.shaped : And.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [], _ =>
    simp [IR.Shaped, And, pt, Size.eval]

theorem Or.shaped : Or.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [], _ =>
    simp [IR.Shaped, Or, pt, Size.eval]

theorem AndNot.shaped : AndNot.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [], _ =>
    simp [IR.Shaped, AndNot, pt, Size.eval]

theorem Mux.shaped : Mux.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ =>
    have h := hx.2.1
    obtain ⟨hlen, hsh⟩ := h
    match xs, hlen with
    | [c, a, b], _ =>
      simp [Mux, IR.env, pt, Size.eval, List.lookup] at hsh
      simp [IR.Shaped, Mux, IR.env, pt, Size.eval, List.lookup, par, port,
        fit_of_length hsh.2.1.1, fit_of_length hsh.2.2.1]
      split <;> simp_all

theorem Inc.shaped : Inc.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [W], _ =>
    simp [IR.Shaped, Inc, IR.env, pt, par, Size.eval]

end SigabaNeo.Graph.Ops
