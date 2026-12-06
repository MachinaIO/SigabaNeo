import PE.Impl.RingBTVW.Params.Family
import PE.Impl.RingBTVW.Params.NoiseGen

/-! # Ring-BTVW decryption and trapdoor margins along the parameter family

All bounds hold at every index, for the full depth 1054 of the branching-program
compilation. The proof only takes powers after bounding their exponents. -/

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo.Lattices SigabaNeo.Lattices.SLP AdvancedEncryption.RingBTVW.Fresh
open AdvancedEncryption.RingBTVW.Concrete (pow_le_pow' pow_mul_le)

variable (n : ℕ)

theorem digit_capacity : 2^(modulusBits n) < 2^(digits n) :=
  Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem wn_le : Fintype.card (Col (digits n)) * degree n ≤ 2^(65*scale n) :=
  Params.Gen.WN_le (digits_le n) (degree_le n) (by have := scale_pos n; omega)

theorem row_le : Fintype.card (Fin 1 × Col (digits n) × Fin (digits n) × Fin (degree n)) *
    (Fintype.card (Col (digits n)) * degree n) + 1 ≤ 2^(159*scale n) :=
  Params.Gen.RW_le (digits_le n) (degree_le n) (by have := scale_pos n; omega)

theorem gsw_le : gswFactor (Fintype.card (Col (digits n)) * degree n) (degree n) (digits n)
    ≤ 2^(48440 * (scale n)^2) := by
  have hs := scale_pos n
  apply Params.Gen.gswFactor_le (digits_le n) (degree_le n) (by omega) (m := 722*scale n)
  · omega
  · nlinarith only [Nat.one_le_of_lt hs, Nat.le_self_pow (by decide : 2 ≠ 0) (scale n)]

theorem gsw_pow_le {m : ℕ} (hm : m ≤ 1054) :
    gswFactor (Fintype.card (Col (digits n)) * degree n) (degree n) (digits n) ^ m
      ≤ 2^(51055760*(scale n)^2) :=
  Params.Gen.gswPow_le (gsw_le n) (by omega) hm

theorem sim_shift {m : ℕ} (hm : m ≤ 1054) :
    RingBTVW.simTrapBound (degree n) (digits n) m ≤ 2^(shiftBits n) := by
  apply Params.Gen.simTrapBound_le (wn_le n) (row_le n) (gsw_pow_le n (m := 1054) le_rfl) hm
  unfold shiftBits
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (scale n)
  omega

theorem real_shift : (Fintype.card (Col (digits n)) * degree n)^2 * 16 ≤ 2^(shiftBits n) := by
  apply Params.Gen.realShift_le (wn_le n)
  unfold shiftBits
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (scale n)
  have := scale_pos n
  omega

theorem noise_ok {Attr : Type} [Fintype Attr] (f : SLP Attr × Wire Attr)
    (hf : SLP.depth f.1 f.2 ≤ 1054) {S : ℕ} (hS : S ≤ 2^(boxBits n)) :
    4 * RingBTVW.noiseBound (Wd := Fin (columns n)) (Wt := RingBTVW.TrapCol (digits n))
      (N := degree n) (digit_capacity n) (2^(floodBits n)) S f + 2 < 2^(modulusBits n) := by
  have hs := scale_pos n
  have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) (scale n)
  have hT := Params.Gen.card_trapCol_le (digits_le n) (by omega) (e := 31*scale n) (by omega)
  have hE := Params.Gen.E_le (columns_le n) (degree_le n) (floodBits n)
    (e := 869*scale n) (by simp only [floodBits]; omega)
  apply Params.Gen.noise_ok (digit_capacity n) (floodBits n) f hf S (wn_le n) (row_le n)
    (gsw_pow_le n (m := 1054) le_rfl) hE
    (pow_mul_le (pow_mul_le hT (degree_le n)) (le_refl (2^(floodBits n)))) hS
  · simp only [floodBits]; omega
  · rw [modulusBits_eq]; unfold boxBits
    norm_num
    omega

theorem abort_prod :
    Fintype.card (RingBTVW.Coef (columns n) (RingBTVW.TrapCol (digits n)) (degree n)) *
      (4 * 2^(shiftBits n) + 1) * 2^n ≤ 2^(boxBits n) := by
  have hs := scale_pos n
  have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) (scale n)
  have h : 1 + 4*digits n ≤ 2^(65*scale n) := by
    have hd := digits_le n
    have hp : 1 ≤ 2^(28*scale n) := Nat.one_le_two_pow
    apply le_trans _ (Nat.pow_le_pow_right (by decide) (show 28*scale n+3 ≤ 65*scale n by omega))
    rw [pow_add]; norm_num; omega
  apply Params.Gen.abort_prod (Params.Gen.card_coef_le (columns_le n) h (degree_le n)
    (e := 102*scale n) (by omega))
  unfold shiftBits boxBits
  have := index_le n
  omega

end AdvancedEncryption.RingBTVW.Family
