import PE.Impl.ExpLUT.Asymptotic.Parameters
import PE.Impl.ExpLUT.Params.Noise

namespace AdvancedEncryption.ExpLUT.Asymptotic

open Prog
open Params (pow_mul_le' pow_le_pow')

theorem degree_bits_le (n : ℕ) : (dims n).N ≤ 2 ^ (24*(n+1)) := by
  apply pow_le_pow'
  change 24 + 2*(n+1).log2 ≤ _
  cases n with
  | zero => decide
  | succ n => have := Nat.log2_le_self (n+1+1); omega

theorem gadget_bits_le (n : ℕ) : (dims n).K ≤ 2 ^ (16*(n+1)) := by
  have hn : n+1 ≤ 2^n := Nat.lt_two_pow_self
  change 2^16 * (n+1) ≤ _
  exact (pow_mul_le' (le_refl (2^16)) hn rfl).trans (pow_le_pow' (by omega))

theorem gfac_bounds (n : ℕ) :
    2 ≤ (setting (dims n)).gfac ∧ (setting (dims n)).gfac ≤ 2 ^ (41*(n+1)) := by
  change 2 ≤ 2 * (dims n).K * (dims n).N ∧ _
  have := (dims n).hK
  have := (dims n).N_pos
  constructor
  · nlinarith
  · change 2 * (dims n).K * (dims n).N ≤ _
    exact (pow_mul_le' (pow_mul_le' (le_refl (2^1)) (gadget_bits_le n) rfl)
      (degree_bits_le n) rfl).trans (pow_le_pow' (by omega))

/-- The Lemma 9 recurrence for growing ring and noise parameters. -/
theorem error_iterate (n x T β χ C B : ℕ) (hT : T ≤ 16)
    (hβ : β ≤ 2^x) (hχ : χ ≤ 2^x) (hC : C ≤ 2^x) (hB : B ≤ 2^x) :
    (stepBound (setting (dims n)) β χ C)^[T] B ≤ 2 ^ (17122*(n+1) + x) := by
  have h := stepBound_iterate_le_pow (setting (dims n))
    (bw := 22) (ed := 41*(n+1)) (et := 16*(n+1)) (x := x)
    (gfac_bounds n).1 (show 1 ≤ 2^22 by decide) (le_refl (2^22))
    (gfac_bounds n).2 (by omega) (gadget_bits_le n) hβ hχ hC hB hT
  apply h.trans (pow_le_pow' ?_)
  change 16 * (22 + 41*(n+1)*(22+2)) + (22 + 41*(n+1)*(22+1) + (x + 16*(n+1) + 41*(n+1) + 3) + 1) ≤ _
  omega

/-- The simulated trapdoor displacement fits in the key box margin. -/
theorem sim_shift_le (n T : ℕ) (hT : T ≤ 16) :
    let S := setting (dims n)
    S.E.W * S.τ * S.E.n * (S.gfac ^ S.b * ((stepBound S 1 1 1)^[T] 1 + 2))
      ≤ 2 ^ shiftBits n := by
  have h := error_iterate n 0 T 1 1 1 1 hT le_rfl le_rfl le_rfl le_rfl
  have add := Params.add_two_le_pow h (by omega)
  apply (Params.simShift_gen (b := 22) (le_refl (2^22)) (gadget_bits_le n)
    (degree_bits_le n) (gfac_bounds n).2 add).trans
  apply pow_le_pow'
  unfold shiftBits
  omega

theorem col_count_le (n : ℕ) :
    Fintype.card (KCol (Wb (dims n)) (Jh (dims n)) (dims n).K (2^22)) ≤ 2^(70*(n+1)) := by
  let u := n+1
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hk : (dims n).K ≤ 2 ^ (40*u) := (gadget_bits_le n).trans (pow_le_pow' (by dsimp [u]; omega))
  have hv : (dims n).N * (dims n).K ≤ 2 ^ (40*u) :=
    pow_mul_le' (degree_bits_le n) (gadget_bits_le n) (by dsimp [u]; omega)
  have pad : 408*u ≤ 2^(40*u) := by
    have h := pow_mul_le' (show 408 ≤ 2^9 by decide) (Nat.lt_two_pow_self.le : u ≤ 2^u) rfl
    exact h.trans (pow_le_pow' (by omega))
  rw [Params.card_KCol_gen]
  simp only [Wb, Jh, Fintype.card_fin, Fintype.card_prod]
  change 2^22 * (3 * ((dims n).N * (dims n).K) + 408*u + (dims n).K) +
    (2^22 * ((22*2) * (2*(dims n).K)) + 2*(dims n).K) ≤ _
  have h : 2^22 * (3 * ((dims n).N * (dims n).K) + 408*u + (dims n).K) +
      (2^22 * ((22*2) * (2*(dims n).K)) + 2*(dims n).K) ≤ 2^29 * 2^(40*u) := by
    norm_num at *; omega
  exact h.trans ((by rw [← pow_add]; exact pow_le_pow' (by dsimp [u]; omega)) : _ ≤ _)

/-- Every accepted key decrypts inside the rounded residue interval. -/
theorem decryption_margin (n T : ℕ) (hT : T ≤ 16) :
    let D := dims n
    4 * corrBound (setting D) (Wb D) (Jh D) T 16 (2 ^ floodBits n) (2 ^ (boxBits n - 1)) + 2 < D.q := by
  let u := n+1
  have he : 16 ≤ 2^floodBits n := (show 16 ≤ 2^4 by decide).trans (pow_le_pow' (by unfold floodBits; omega))
  have err := error_iterate n (floodBits n) T _ 16 _ _ hT le_rfl he le_rfl le_rfl
  have hm : max 16 (evalBound (setting (dims n)) T 16 (2^floodBits n)) ≤
      2^(17122*u + floodBits n) := max_le (he.trans (pow_le_pow' (by omega))) err
  let E := 70*u + (24*u + (17122*u + floodBits n) + (boxBits n - 1))
  have bound := pow_mul_le' (col_count_le n) (pow_mul_le'
    (pow_mul_le' (degree_bits_le n) hm rfl) (le_refl (2^(boxBits n - 1))) rfl) (γ := E) rfl
  have h32 : 32 ≤ 2^E := (show 32 ≤ 2^5 by decide).trans (pow_le_pow' (by dsimp [E,u]; omega))
  apply Params.four_lt_gen (Nat.add_le_add_left bound 16) h32
  change 8 * 2^E ≤ 2^modulusBits n
  calc
    8 * 2^E = 2^(E+3) := by rw [pow_add 2 E 3, Nat.mul_comm 8]; rfl
    _ ≤ _ := pow_le_pow' (by dsimp [E,u,boxBits,floodBits,modulusBits]; omega)

end AdvancedEncryption.ExpLUT.Asymptotic
