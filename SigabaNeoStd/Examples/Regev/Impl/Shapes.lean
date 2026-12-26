import SigabaNeoStd.Examples.Regev.Impl.Basic
import SigabaNeoStd.Examples.Regev.ReductionIR

/-! # Output counts and bit widths of the Regev IRs -/

namespace SigabaNeo.Examples.Regev

open SigabaNeo.Graph SigabaNeo.Tape

private theorem modFits (x w : ℕ) : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem cbdFits (w η : ℕ) (bs : List Bool) : cbdValue w η bs < 2 ^ w := by
  unfold cbdValue
  have hp : (0 : ℤ) < 2 ^ w := by positivity
  apply (Int.toNat_lt (Int.emod_nonneg _ hp.ne')).mpr
  push_cast
  exact Int.emod_lt_of_pos _ hp

private theorem chunkCount (n w : ℕ) (bs : List Bool) : (chunks n w bs).length = n := by
  simp [chunks]

private theorem chunksFit (n w : ℕ) (bs : List Bool) : ∀ y ∈ chunks n w bs, y < 2 ^ w := by
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  rw [ofBits_eq_bitsVal]
  apply lt_of_lt_of_eq (bitsVal_lt _)
  congr 1
  simp only [List.length_append, List.length_replicate, List.length_take]
  omega

private theorem fitCount (n : ℕ) (xs : List ℕ) : (fit n xs).length = n := by
  simp [fit]

private theorem fitBits (n : ℕ) (bs : List Bool) : ∀ y ∈ fit n (bitsToNats bs), y < 2 := by
  intro y hy
  rcases List.mem_append.mp (List.mem_of_mem_take hy) with h | h
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    exact Bool.toNat_lt _
  · rw [(List.mem_replicate.mp h).2]
    decide

private theorem frameCount (bs : List Bool) : (frameBits bs).length = 2 * bs.length + 1 := by
  simp [frameBits, List.length_flatMap, Nat.mul_comm]

private theorem frameFits (bs : List Bool) : ∀ y ∈ bitsToNats bs, y < 2 := by
  intro y hy
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
  exact Bool.toNat_lt _

private theorem unframeCount (m : ℕ) (w : List Bool) : (unframeN m w).length = m := by
  induction m generalizing w <;> simp [unframeN, *]

private theorem bitFits (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide

attribute [local simp] modFits cbdFits chunkCount fitCount frameCount unframeCount bitFits

theorem Uniform.shaped : Uniform.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ =>
    simp [IR.Shaped, Uniform, IR.env, pt, par, Size.eval, List.lookup]
    exact chunksFit _ _ _

theorem CBD.shaped : CBD.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w, η], _ =>
    simp [IR.Shaped, CBD, IR.env, pt, par, Size.eval, List.lookup]

theorem MatVec.shaped : MatVec.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [m, n, w], _ =>
    simp [IR.Shaped, MatVec, IR.env, pt, par, Size.eval, List.lookup]

theorem TMatVec.shaped : TMatVec.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [m, n, w], _ =>
    simp [IR.Shaped, TMatVec, IR.env, pt, par, Size.eval, List.lookup]

theorem MaskDot.shaped : MaskDot.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [m, w], _ =>
    simp [IR.Shaped, MaskDot, IR.env, pt, par, Size.eval, List.lookup]

theorem Decrypt.shaped : Decrypt.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ =>
    simp [IR.Shaped, Decrypt, pt, par, Size.eval]

theorem Pack.shaped : Pack.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ =>
    simp [IR.Shaped, Pack, IR.env, pt, par, Size.eval, List.lookup]
    exact chunksFit _ _ _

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
    have len (bs : List Bool) : (bitsToNats bs).length = bs.length := by simp [bitsToNats]
    simp [IR.Shaped, Frame, IR.env, pt, par, Size.eval, len, length_natsToBits_eq]
    exact fun _ hy => Nat.le_of_lt_succ (frameFits _ _ hy)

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
    exact chunksFit _ _ _

theorem DecodeLR.shaped : DecodeLR.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [L, W], _ =>
    simp only [DecodeLR]
    split <;> simp [IR.Shaped, pt, Size.eval]

theorem ParseSample.shaped : ParseSample.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [m, n, K, N, W], _ =>
    simp [IR.Shaped, ParseSample, IR.env, pt, par, Size.eval, List.lookup, parseSample]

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
      have fitEq {xs : List ℕ} (e : xs.length = n) : fit n xs = xs := by
        rw [fit, ← e, List.take_left]
      simp [IR.Shaped, Mux, IR.env, pt, Size.eval, List.lookup, par, port,
        fitEq hsh.2.1.1, fitEq hsh.2.2.1]
      split <;> simp_all

theorem Inc.shaped : Inc.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [W], _ =>
    simp [IR.Shaped, Inc, IR.env, pt, par, Size.eval]

end SigabaNeo.Examples.Regev
