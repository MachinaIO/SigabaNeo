import SigabaNeoStd.Lattices.PKE.Regev.Component
import SigabaNeoStd.Circuit.Ops.Basic

/-! # Output shapes of the Regev bit operations -/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit SigabaNeo.Circuit.Ops

private theorem modFits (x w : ℕ) : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)

attribute [local simp] modFits Bool.toNat_le

theorem MaskDot.shaped : MaskDot.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [m, w], _ =>
    simp [Component.Shaped, MaskDot, Component.env, pt, par, Size.eval, List.lookup]

theorem Decrypt.shaped : Decrypt.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ =>
    simp [Component.Shaped, Decrypt, pt, par, Size.eval]

end SigabaNeo.Lattices.PKE.Regev
