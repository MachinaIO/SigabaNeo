import PE.ExpLUT.Bounds.Arith
import PE.ExpLUT.CorrectBound

/-!
# Noise bounds at `dims S κ`

Lemma 9's iterate in exponents (generic, `stepBound_iterate_le_pow`), then at `dims S κ` with
`u = unit S κ`:

* **`error_iterate`**: for `T ≤ κ` and `β, B_χ, B_C, B₀ ≤ 2^x`, `step^[T] B₀ ≤ 2^{6u² + x}`;
* **`sim_shift_le`**: the shifts of the simulated trapdoor of Lemma 11 (`W τ n (D^b (step^[T] 1 +
  2))`) are at most `2^{shiftBits}`;
* **`real_shift_le`**: the shifts of the real trapdoor (`τ n` for a binary `T`) are at most
  `2^{shiftBits}`;
* **`decryption_margin`**: `4 (corrBound + 1) + 2 < q` for the errors `CBD(16)` (`B_χ = 16`), the
  flooding width `2^{floodBits}` and keys within `2^{boxBits − 1}`.
-/

namespace AdvancedCryptography.ExpLUT.Bounds

open SigabaNeo.Lattices Dim

section Generic

variable {R : Type*} [CommRing R] (S : Setting R)

theorem gammaB_le_pow {bw ed : ℕ} (hW : S.E.W ≤ 2 ^ bw) (hD : S.gfac ≤ 2 ^ ed) :
    gammaB S ≤ 2 ^ (bw + ed * (S.b + 2)) := by
  unfold gammaB
  rw [pow_add 2 bw, pow_mul 2 ed]
  exact Nat.mul_le_mul hW (Nat.pow_le_pow_left hD _)

theorem deltaInner_le {τ g β Bχ BC c d a : ℕ} (hτ : τ ≤ c) (hg : g ≤ d) (hβ : β ≤ a) (hχ : Bχ ≤ a)
    (hC : BC ≤ a) (hc : 1 ≤ c) (hd : 2 ≤ d) :
    2 * τ * g * β + BC + 2 * (2 * τ * β + 2 * Bχ) ≤ 8 * c * d * a := by
  have h1 : τ * g * β ≤ c * d * a := Nat.mul_le_mul (Nat.mul_le_mul hτ hg) hβ
  have h2 : τ * β ≤ c * a := Nat.mul_le_mul hτ hβ
  have hca : a ≤ c * a := Nat.le_mul_of_pos_left a hc
  have hcda : 2 * (c * a) ≤ c * d * a := by
    calc 2 * (c * a) = c * 2 * a := by ring
      _ ≤ c * d * a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
  calc 2 * τ * g * β + BC + 2 * (2 * τ * β + 2 * Bχ)
      = 2 * (τ * g * β) + BC + 4 * (τ * β) + 4 * Bχ := by ring
    _ ≤ 2 * (c * d * a) + a + 4 * (c * a) + 4 * a := by omega
    _ ≤ 8 * c * d * a := by
      have e : 8 * c * d * a = 8 * (c * d * a) := by ring
      rw [e]; omega

theorem deltaB_le_pow {bw ed et x β Bχ BC : ℕ} (hW : S.E.W ≤ 2 ^ bw) (hD : S.gfac ≤ 2 ^ ed)
    (hed : 1 ≤ ed) (hτ : S.τ ≤ 2 ^ et) (hβ : β ≤ 2 ^ x) (hχ : Bχ ≤ 2 ^ x) (hC : BC ≤ 2 ^ x) :
    deltaB S β Bχ BC ≤ 2 ^ (bw + ed * (S.b + 1) + (x + et + ed + 3)) := by
  unfold deltaB
  have hd : 2 ≤ 2 ^ ed :=
    (show 2 = 2 ^ 1 from rfl).le.trans (Nat.pow_le_pow_right (n := 2) (by norm_num) hed)
  have hin := deltaInner_le hτ hD hβ hχ hC Nat.one_le_two_pow hd
  have e : 2 ^ (x + et + ed + 3) = 8 * 2 ^ et * 2 ^ ed * 2 ^ x := by
    rw [pow_add 2 (x + et + ed) 3, pow_add 2 (x + et) ed, pow_add 2 x et]; ring
  rw [← e] at hin
  rw [pow_add 2 (bw + ed * (S.b + 1)), pow_add 2 bw, pow_mul 2 ed]
  exact Nat.mul_le_mul (Nat.mul_le_mul hW (Nat.pow_le_pow_left hD _)) hin

theorem le_stepBound (hD : 1 ≤ S.gfac) (hW : 1 ≤ S.E.W) (β Bχ BC E : ℕ) :
    E ≤ stepBound S β Bχ BC E := by
  unfold stepBound
  have h1 : S.gfac * E + 2 * S.τ * S.gfac * β + BC ≤
      (autBound S β Bχ)^[S.b] (S.gfac * E + 2 * S.τ * S.gfac * β + BC) :=
    le_autBound_iterate hD β Bχ _ 0 S.b (Nat.zero_le _)
  have h2 : E ≤ S.gfac * E := Nat.le_mul_of_pos_left E hD
  calc E ≤ (autBound S β Bχ)^[S.b] (S.gfac * E + 2 * S.τ * S.gfac * β + BC) := by omega
    _ ≤ S.gfac * (autBound S β Bχ)^[S.b] (S.gfac * E + 2 * S.τ * S.gfac * β + BC) :=
        Nat.le_mul_of_pos_left _ hD
    _ ≤ S.E.W * (S.gfac * (autBound S β Bχ)^[S.b] (S.gfac * E + 2 * S.τ * S.gfac * β + BC)) :=
        Nat.le_mul_of_pos_left _ hW

theorem stepBound_iterate_mono (hD : 1 ≤ S.gfac) (hW : 1 ≤ S.E.W) (β Bχ BC B0 : ℕ) {T T' : ℕ}
    (h : T ≤ T') : (stepBound S β Bχ BC)^[T] B0 ≤ (stepBound S β Bχ BC)^[T'] B0 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_stepBound S hD hW _ _ _ _)

/-- **Lemma 9 in exponents**: for every `T ≤ Tm`, `step^[T] B₀ ≤ 2^{Tm g + (δ + 1)}` with
`g = bw + ed(b+2)` and `δ = bw + ed(b+1) + (x + et + ed + 3)`. -/
theorem stepBound_iterate_le_pow {bw ed et x β Bχ BC B0 T Tm : ℕ} (hD2 : 2 ≤ S.gfac)
    (hW1 : 1 ≤ S.E.W) (hW : S.E.W ≤ 2 ^ bw) (hD : S.gfac ≤ 2 ^ ed) (hed : 1 ≤ ed)
    (hτ : S.τ ≤ 2 ^ et) (hβ : β ≤ 2 ^ x) (hχ : Bχ ≤ 2 ^ x) (hC : BC ≤ 2 ^ x) (hB0 : B0 ≤ 2 ^ x)
    (hT : T ≤ Tm) :
    (stepBound S β Bχ BC)^[T] B0 ≤
      2 ^ (Tm * (bw + ed * (S.b + 2)) + (bw + ed * (S.b + 1) + (x + et + ed + 3) + 1)) := by
  refine (stepBound_iterate_mono S (by omega) hW1 β Bχ BC B0 hT).trans ?_
  refine (stepBound_iterate_le hD2 hW1 β Bχ BC B0 Tm).trans ?_
  have hγ : gammaB S ^ Tm ≤ 2 ^ (Tm * (bw + ed * (S.b + 2))) := by
    rw [Nat.mul_comm Tm, pow_mul 2 _ Tm]
    exact Nat.pow_le_pow_left (gammaB_le_pow S hW hD) _
  have hΔ := deltaB_le_pow S hW hD hed hτ hβ hχ hC
  have hx : B0 ≤ 2 ^ (bw + ed * (S.b + 1) + (x + et + ed + 3)) :=
    hB0.trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega))
  have hs : B0 + deltaB S β Bχ BC ≤ 2 ^ (bw + ed * (S.b + 1) + (x + et + ed + 3) + 1) := by
    rw [pow_succ]; omega
  rw [pow_add 2 (Tm * (bw + ed * (S.b + 2)))]
  exact Nat.mul_le_mul hγ hs

end Generic

/-! ### At `dims S κ` -/

variable (S κ : ℕ)

theorem addr_kappa_le_unit : κ * (addr S + 2) + (addr S + 1) ≤ unit S κ := by
  rw [unit_eq]; unfold X; nlinarith

theorem sixteen_le_unit' : 16 ≤ unit S κ := sixteen_le_unit S κ

/-- **Lemma 9 at `dims S κ`**: `step^[T] B₀ ≤ 2^{6u² + x}` for `T ≤ κ` and all bounds within `2^x`. -/
theorem error_iterate {x β χ C B T : ℕ} (hT : T ≤ κ) (hβ : β ≤ 2 ^ x) (hχ : χ ≤ 2 ^ x)
    (hC : C ≤ 2 ^ x) (hB : B ≤ 2 ^ x) :
    (stepBound (setting (dims S κ)) β χ C)^[T] B ≤ 2 ^ (6 * unit S κ ^ 2 + x) := by
  have hE := E_le_unit S κ
  have h16 := sixteen_le_E S κ
  have hu := addr_kappa_le_unit S κ
  have hu16 := sixteen_le_unit S κ
  have h := stepBound_iterate_le_pow (setting (dims S κ)) (bw := addr S) (ed := 5 * E S κ)
    (et := 3 * E S κ) (Tm := κ) (two_le_gfac (dims S κ)) (one_le_W _) le_rfl (gfac_le S κ)
    (by omega) (K_le S κ) hβ hχ hC hB hT
  refine h.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  change κ * (addr S + 5 * E S κ * (addr S + 2)) +
    (addr S + 5 * E S κ * (addr S + 1) + (x + 3 * E S κ + 5 * E S κ + 3) + 1) ≤ _
  have hp : E S κ * (κ * (addr S + 2) + (addr S + 1)) ≤ unit S κ * unit S κ :=
    Nat.mul_le_mul hE hu
  have hq : 10 * unit S κ ≤ unit S κ * unit S κ := Nat.mul_le_mul_right _ (by omega)
  have hk : κ * addr S + addr S ≤ unit S κ := by
    have : κ * addr S ≤ κ * (addr S + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have e1 : κ * (addr S + 5 * E S κ * (addr S + 2)) + (addr S + 5 * E S κ * (addr S + 1) +
      (x + 3 * E S κ + 5 * E S κ + 3) + 1) =
      (κ * addr S + addr S) + 5 * (E S κ * (κ * (addr S + 2) + (addr S + 1))) + 8 * E S κ + 4 + x := by
    ring
  rw [e1, sq]
  omega

/-- **The simulated trapdoor is covered**: its shifts are at most `2^{shiftBits}`. -/
theorem sim_shift_le {T : ℕ} (hT : T ≤ κ) :
    (setting (dims S κ)).E.W * (setting (dims S κ)).τ * (setting (dims S κ)).E.n *
        ((setting (dims S κ)).gfac ^ (setting (dims S κ)).b *
          ((stepBound (setting (dims S κ)) 1 1 1)^[T] 1 + 2)) ≤ 2 ^ shiftBits S κ := by
  have hE := E_le_unit S κ
  have h16 := sixteen_le_E S κ
  have hu16 := sixteen_le_unit S κ
  have one : (1 : ℕ) ≤ 2 ^ 0 := le_rfl
  have he := error_iterate S κ (x := 0) hT one one one one
  rw [Nat.add_zero] at he
  have h2 : (stepBound (setting (dims S κ)) 1 1 1)^[T] 1 + 2 ≤ 2 ^ (6 * unit S κ ^ 2 + 1) := by
    have hu1 : 1 ≤ unit S κ ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : 2 ≤ 2 ^ (6 * unit S κ ^ 2) :=
      (show 2 = 2 ^ 1 from rfl).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_succ]; omega
  have hg : (setting (dims S κ)).gfac ^ (setting (dims S κ)).b ≤ 2 ^ (5 * E S κ * addr S) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (gfac_le S κ) _
  have h := pmul (pmul (pmul (W_le S κ) (K_le S κ)) (N_le S κ)) (pmul hg h2)
  refine h.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hp : E S κ * addr S ≤ unit S κ * unit S κ := Nat.mul_le_mul hE (addr_le_unit S κ)
  unfold shiftBits
  rw [sq] at *
  nlinarith

/-- **The real trapdoor is covered**: `τ n ≤ 2^{shiftBits}`. -/
theorem real_shift_le : (setting (dims S κ)).τ * ((setting (dims S κ)).E.n * 1) ≤ 2 ^ shiftBits S κ := by
  have hE := E_le_unit S κ
  have hu16 := sixteen_le_unit S κ
  rw [mul_one]
  refine (pmul (K_le S κ) (N_le S κ)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  unfold shiftBits
  nlinarith

/-- **The decryption margin**: `4 (corrBound + 1) + 2 < q` for `T ≤ κ`, `B_χ = 16`, the flooding
width `2^{floodBits}` and keys within `2^{boxBits − 1}`. -/
theorem decryption_margin {T : ℕ} (hT : T ≤ κ) :
    4 * (corrBound (setting (dims S κ)) (Wb (dims S κ)) (Jh (dims S κ)) T 16 (2 ^ floodBits S κ)
        (2 ^ (boxBits S κ - 1)) + 1) + 2 < (dims S κ).q := by
  have hE := E_le_unit S κ
  have h16 := sixteen_le_E S κ
  have hu16 := sixteen_le_unit S κ
  have h16f : 16 ≤ 2 ^ floodBits S κ :=
    (show 16 = 2 ^ 4 from rfl).le.trans (Nat.pow_le_pow_right (by norm_num) (by unfold floodBits; omega))
  have he := error_iterate S κ (x := floodBits S κ) hT le_rfl h16f le_rfl le_rfl
  have hm : max 16 (evalBound (setting (dims S κ)) T 16 (2 ^ floodBits S κ)) ≤
      2 ^ (6 * unit S κ ^ 2 + floodBits S κ) :=
    max_le (h16f.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) he
  have hmain := pmul (card_KCol_le S κ) (pmul (pmul (N_le S κ) hm) (le_refl (2 ^ (boxBits S κ - 1))))
  set P := 8 * E S κ + (E S κ + (6 * unit S κ ^ 2 + floodBits S κ) + (boxBits S κ - 1))
  have hP : P + 4 ≤ modBits S κ := by
    simp only [P, floodBits, boxBits, modBits]
    have : boxBits S κ - 1 ≤ 256 * unit S κ ^ 2 := Nat.sub_le _ _
    unfold boxBits at this
    rw [sq] at *
    nlinarith
  have hc : corrBound (setting (dims S κ)) (Wb (dims S κ)) (Jh (dims S κ)) T 16 (2 ^ floodBits S κ)
      (2 ^ (boxBits S κ - 1)) ≤ 16 + 2 ^ P := by
    unfold corrBound
    exact Nat.add_le_add_left hmain 16
  have h32 : 32 ≤ 2 ^ P := (show 32 = 2 ^ 5 from rfl).le.trans
    (Nat.pow_le_pow_right (by norm_num) (by simp only [P]; omega))
  have hq : 16 * 2 ^ P ≤ 2 ^ modBits S κ := by
    rw [show 16 = 2 ^ 4 from rfl, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  show _ < 2 ^ modBits S κ - 1
  omega

end AdvancedCryptography.ExpLUT.Bounds
