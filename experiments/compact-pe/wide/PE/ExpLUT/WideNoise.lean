import PE.ExpLUT.AffineNoise
import PE.ExpLUT.WideParams
import PE.ExpLUT.Bounds.Correct

/-!
# Noise margins for h-bit digits at the original compact modulus

All bounds include the factor δ in gadget products, the last decomposition
of the simulated trapdoor, and the gadget coordinates of the real key.
The coefficient modulus, flooding width and key boxes stay fixed.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Wide
open SigabaNeo.Lattices Dim Bounds

variable (D : Dims) {h t : ℕ}

def normOf (hc : D.K ≤ h * t) : NormSpec (instanceOf D hc) :=
  let cover := D.q_le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
  cnormSpecOfDigits D.e D.b ((2 : ZMod D.q) ^ (D.K - D.b))
    (two_pow_mul_two_pow_sub_mersenne D.hb) D.N_pos D.W_dvd D.hlt D.h2
    (gadget D.N D.q h t cover) (g_nat cover) (δ := 2 ^ h - 1)
    (fun a i => window_small h a i.val)

variable (S κ : ℕ)

def norm : NormSpec (scheme S κ) := normOf (dims S κ) (bit_factorization S κ).le

theorem norm_eq (a : Rg (dims S κ)) : (norm S κ).nrm a = cnorm a := rfl

theorem lemma8 : Lemma8 (scheme S κ) := table_law (dims S κ) (bit_factorization S κ).le

def helpers : HelperMap (scheme S κ) (Jh (dims S κ)) where
  je := je (dims S κ)
  fwd i := (i, 0)
  inv i := (i, 1)
  je_fwd i := by simp [je]
  je_inv i := by simp [je]; rfl

theorem digit_count_le : (scheme S κ).τ ≤ (dims S κ).K := by
  rw [bit_factorization]
  exact Nat.le_mul_of_pos_left _ (by have := width_bits_lb S κ; omega)

theorem digits_positive : 1 ≤ (scheme S κ).τ := by
  change 1 ≤ 8 * unit S κ
  have := sixteen_le_unit S κ
  omega

theorem τ_pow : (scheme S κ).τ ≤ 2 ^ E S κ := (digit_count_le S κ).trans (K_tight S κ)

theorem δ_pow : (scheme S κ).digitBound ≤ 2 ^ E S κ := Nat.sub_le _ 1

theorem factor_lower : 2 ≤ (scheme S κ).gfac := by
  apply (scheme S κ).two_le_gfac (digits_positive S κ)
  change 0 < 2 ^ widthBits S κ - 1
  have := width_bits_lb S κ
  have := Nat.lt_two_pow_self (n := widthBits S κ)
  omega

theorem factor_upper : (scheme S κ).gfac ≤ 2 ^ (3 * E S κ) := by
  have hg := gfac_tight S κ
  have hu : 2 * (scheme S κ).τ * (dims S κ).N ≤ 2 ^ (2 * E S κ) := by
    rw [Setting.gfac, setting_digitBound, mul_one] at hg
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (digit_count_le S κ))).trans hg
  rw [Setting.gfac, ← mul_assoc (2 * (scheme S κ).τ)]
  exact pmono (pmul hu (δ_pow S κ)) (by omega)

theorem cards (m j w t : ℕ) :
    Fintype.card (KCol (Fin m) (Fin j × Fin 2) t w) =
      w * (m + t) + (w * (j * 2 * (2 * t)) + 2 * t) := by
  simp only [KCol, BCol, Col, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem columns_le :
    Fintype.card (KCol (Wb (dims S κ)) (Jh (dims S κ)) (scheme S κ).τ (scheme S κ).E.W) ≤
      2 ^ (8 * E S κ) := by
  refine le_trans ?_ (card_KCol_le S κ)
  rw [cards, card_KCol]
  change 2 ^ (dims S κ).b * ((dims S κ).mb + (scheme S κ).τ) +
    (2 ^ (dims S κ).b * ((dims S κ).b * 2 * (2 * (scheme S κ).τ)) + 2 * (scheme S κ).τ) ≤ _
  have := digit_count_le S κ
  gcongr

/-- The exponent used for the entire evaluation, excluding the initial error bits. -/
def growth : ℕ := κ * (addr S + 3 * E S κ * (addr S + 2)) + (E S κ + 5)

theorem error {x β χ C B T : ℕ} (hT : T ≤ κ) (hβ : β ≤ 2 ^ x) (hχ : χ ≤ 2 ^ x)
    (hC : C ≤ 2 ^ x) (hB : B ≤ 2 ^ x) :
    (stepBound (scheme S κ) β χ C)^[T] B ≤ 2 ^ (growth S κ + x) := by
  refine (potential_pow (scheme S κ) (bw := addr S) (factor_lower S κ)
    (digits_positive S κ) le_rfl (factor_upper S κ) (τ_pow S κ) hβ hχ hC hB hT).trans ?_
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  change κ * (addr S + 3 * E S κ * (addr S + 2)) + (x + E S κ + 5) ≤ _
  unfold growth
  omega

/-- The remaining headroom covers either trapdoor and the final decoding step. -/
theorem space :
    growth S κ + 3 * E S κ * addr S + 10 * E S κ + 8 ≤ 3 * volume S κ := by
  have hb : addr S ≤ E S κ := by unfold E X; omega
  have hk := Nat.mul_le_mul_left κ hb
  have he := sixteen_le_E S κ
  rw [growth, volume_eq, unit_eq]
  unfold X
  nlinarith

theorem sim_shift {T : ℕ} (hT : T ≤ κ) :
    (scheme S κ).E.W * (scheme S κ).τ * ((scheme S κ).E.n * (scheme S κ).digitBound) *
        ((scheme S κ).gfac ^ (scheme S κ).b *
          ((stepBound (scheme S κ) 1 1 1)^[T] 1 + 2)) ≤ 2 ^ shiftBits S κ := by
  have he := error S κ (x := 0) hT le_rfl le_rfl le_rfl le_rfl
  rw [Nat.add_zero] at he
  have h2 : 2 ≤ 2 ^ growth S κ :=
    pmono (pconst (show 2 ≤ 2 ^ 1 by decide)) (by unfold growth; omega)
  have hg : (scheme S κ).gfac ^ (scheme S κ).b ≤ 2 ^ (3 * E S κ * addr S) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (factor_upper S κ) _
  have hh := pmul (pmul (W_le S κ) (τ_pow S κ)) (pmul (N_le S κ) (δ_pow S κ))
  exact pmono (pmul hh (pmul hg (padd he h2))) (by
    have := space S κ; unfold shiftBits; omega)

theorem real_shift :
    (scheme S κ).τ * ((scheme S κ).E.n * (1 * (scheme S κ).digitBound)) ≤ 2 ^ shiftBits S κ := by
  rw [one_mul]
  exact pmono (pmul (τ_pow S κ) (pmul (N_le S κ) (δ_pow S κ))) (by
    have := space S κ; unfold shiftBits; omega)

theorem margin {T : ℕ} (hT : T ≤ κ) :
    4 * (corrBound (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) T 16 (2 ^ floodBits S κ)
        (2 ^ (boxBits S κ - 1)) + 1) + 2 < (dims S κ).q := by
  have h16 := sixteen_le_E S κ
  have hu16 := sixteen_le_unit S κ
  have h16f : 16 ≤ 2 ^ floodBits S κ :=
    pmono (pconst (show 16 ≤ 2 ^ 4 by decide)) (by unfold floodBits; omega)
  have he := error S κ (x := floodBits S κ) hT le_rfl h16f le_rfl le_rfl
  have hm : max 16 (evalBound (scheme S κ) T 16 (2 ^ floodBits S κ)) ≤
      2 ^ (growth S κ + floodBits S κ) := max_le (pmono h16f (by omega)) he
  have hmain := pmul (columns_le S κ) (pmul (pmul (N_le S κ) hm) (le_refl (2 ^ (boxBits S κ - 1))))
  set P := 8 * E S κ + (E S κ + (growth S κ + floodBits S κ) + (boxBits S κ - 1))
  have hP : P + 4 ≤ modBits S κ := by
    simp only [P, floodBits, boxBits, modBits]
    have := room S κ
    have := space S κ
    omega
  have hc : corrBound (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) T 16 (2 ^ floodBits S κ)
      (2 ^ (boxBits S κ - 1)) ≤ 16 + 2 ^ P := by
    unfold corrBound
    exact Nat.add_le_add_left hmain 16
  have h32 : 32 ≤ 2 ^ P := pmono (pconst (show 32 ≤ 2 ^ 5 by decide)) (by unfold P; omega)
  have hq : 16 * 2 ^ P ≤ 2 ^ modBits S κ := by
    rw [show 16 = 2 ^ 4 from rfl, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  show _ < 2 ^ modBits S κ - 1
  omega

end AdvancedCryptography.ExpLUT.Wide
