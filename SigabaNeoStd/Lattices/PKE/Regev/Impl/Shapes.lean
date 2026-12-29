import SigabaNeoStd.Lattices.PKE.Regev.Component
import SigabaNeoStd.Circuit.Ops.Basic

/-! # Output counts and bit widths of the Regev operations -/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape

private theorem modFits (x w : ℕ) : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem cbdFits (w η : ℕ) (bs : List Bool) : cbdValue w η bs < 2 ^ w := by
  unfold cbdValue
  have hp : (0 : ℤ) < 2 ^ w := by positivity
  apply (Int.toNat_lt (Int.emod_nonneg _ hp.ne')).mpr
  push_cast
  exact Int.emod_lt_of_pos _ hp

private theorem unframeCount (m : ℕ) (w : List Bool) : (unframeN m w).length = m := by
  induction m generalizing w <;> simp [unframeN, *]

attribute [local simp] modFits cbdFits unframeCount Bool.toNat_le

theorem CBD.shaped : CBD.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w, η], _ =>
    simp [Component.Shaped, CBD, Component.env, pt, par, Size.eval, List.lookup]

theorem MatVec.shaped : MatVec.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [m, n, w], _ =>
    simp [Component.Shaped, MatVec, Component.env, pt, par, Size.eval, List.lookup]

theorem TMatVec.shaped : TMatVec.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [m, n, w], _ =>
    simp [Component.Shaped, TMatVec, Component.env, pt, par, Size.eval, List.lookup]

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

theorem DecodeLR.shaped : DecodeLR.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [L, W], _ =>
    simp only [DecodeLR]
    split <;> simp [Component.Shaped, pt, Size.eval]

theorem ParseSample.shaped : ParseSample.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [m, n, K, N, W], _ =>
    simp [Component.Shaped, ParseSample, Component.env, pt, par, Size.eval, List.lookup, parseSample]

end SigabaNeo.Lattices.PKE.Regev
