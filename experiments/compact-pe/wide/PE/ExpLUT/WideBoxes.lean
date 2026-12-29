import PE.ExpLUT.WideNoise
import PE.ExpLUT.PackedGame

/-!
# Key sampling for the shorter state

Use the same radii as the binary scheme, with the number of coordinates
adjusted to the shorter gadget. Both the real and the simulated shift fit.
-/
noncomputable section

namespace AdvancedCryptography.ExpLUT.Wide
open SigabaNeo.Lattices Cslib Dim Samplers Predicate Bounds
open scoped ENNReal

variable (S κ : ℕ)

abbrev Plain := PIdx (Wb (dims S κ)) (Jh (dims S κ)) (scheme S κ).τ (scheme S κ).E.W
abbrev Digits := ZIdx (scheme S κ).τ (scheme S κ).E.W

def outerSet : Finset (Plain S κ → Rg (dims S κ)) :=
  famBig (dims S κ).q (dims S κ).N (Plain S κ) (boxBits S κ) (two_pow_boxBits_le_q S κ)

theorem outer_mem : (outerSet S κ).Nonempty :=
  famBig_nonempty (boxBits S κ) (two_pow_boxBits_le_q S κ)

def trimmed : Finset (Plain S κ → Rg (dims S κ)) :=
  famBall (dims S κ).q (dims S κ).N (Plain S κ) (2 ^ (boxBits S κ - 1) - 1 - 2 ^ shiftBits S κ)

def coreSet : Finset (Plain S κ → Rg (dims S κ)) :=
  famBall (dims S κ).q (dims S κ).N (Plain S κ)
    (2 ^ (boxBits S κ - 1) - 1 - 2 * 2 ^ shiftBits S κ)

def decompose : (Fin (scheme S κ).E.W → Rg (dims S κ)) → Digits S κ → Rg (dims S κ) :=
  gadDec (S := scheme S κ)

theorem roundtrip (y : Fin (scheme S κ).E.W → Rg (dims S κ)) :
    gadZ (decompose S κ y) = y := gadZ_gadDec _

theorem plain_card (m j w t : ℕ) :
    Fintype.card (PIdx (Fin m) (Fin j × Fin 2) t w) = w*m + (w*(j*2*(2*t)) + 2*t) := by
  simp only [PIdx, Col, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem plain_size : Fintype.card (Plain S κ) ≤ 2 ^ (8 * E S κ) := by
  refine le_trans ?_ (card_PIdx_le S κ)
  unfold Plain
  rw [plain_card, card_PIdx]
  change 2 ^ (dims S κ).b * (dims S κ).mb +
    (2 ^ (dims S κ).b * ((dims S κ).b * 2 * (2 * (scheme S κ).τ)) + 2 * (scheme S κ).τ) ≤ _
  have := digit_count_le S κ
  gcongr

theorem cover (T : (Digits S κ → Rg (dims S κ)) → Plain S κ → Rg (dims S κ))
    (hT : ∀ y p, cnorm (T (decompose S κ y) p) ≤ 2 ^ shiftBits S κ) :
    ∀ x ∈ trimmed S κ, ∀ y, x + T (decompose S κ y) ∈ outerSet S κ := by
  intro x hx y
  have h2 := two_shift_le S κ
  refine famBall_subset_big (boxBits S κ) (two_pow_boxBits_le_q S κ) (one_le_boxBits S κ) ?_
  exact famBall_mono (by omega) (add_mem_famBall hx (hT y))

theorem core_subset : coreSet S κ ⊆ outerSet S κ :=
  (famBall_mono (by omega)).trans
    (famBall_subset_big (boxBits S κ) (two_pow_boxBits_le_q S κ) (one_le_boxBits S κ))

theorem core_shift (T : (Digits S κ → Rg (dims S κ)) → Plain S κ → Rg (dims S κ))
    (hT : ∀ y p, cnorm (T (decompose S κ y) p) ≤ 2 ^ shiftBits S κ) :
    ∀ p ∈ coreSet S κ, ∀ y, p - T (decompose S κ y) ∈ trimmed S κ := by
  intro p hp y
  have h2 := two_shift_le S κ
  exact famBall_mono (by omega) (sub_mem_famBall hp (hT y))

theorem reject_product :
    Fintype.card (Plain S κ) * (dims S κ).N * (4 * 2 ^ shiftBits S κ + 1) * 2 ^ κ ≤
      2 ^ boxBits S κ := by
  have hE := E_le_unit S κ
  have hu := sixteen_le_unit S κ
  have h4 : 4 * 2 ^ shiftBits S κ + 1 ≤ 2 ^ (shiftBits S κ + 3) := by
    have e : 2 ^ (shiftBits S κ + 3) = 8 * 2 ^ shiftBits S κ := by rw [pow_add]; ring
    have : 1 ≤ 2 ^ shiftBits S κ := Nat.one_le_two_pow
    omega
  have hX := sixteen_le_X S
  have hk : 2 ^ κ ≤ 2 ^ unit S κ := Nat.pow_le_pow_right (by norm_num) (by rw [unit_eq]; nlinarith)
  refine (pmul (pmul (pmul (plain_size S κ) (N_le S κ)) h4) hk).trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have := room S κ
  unfold shiftBits boxBits
  omega

/-- **The abort probability** of one try of key generation: at most `2^{−κ}` for every trapdoor with
shifts within `2^{shiftBits}`. -/
theorem reject_le (M : HelperMap (scheme S κ) (Jh (dims S κ))) {Pos : Type}
    (mpk : MPK (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) Pos) (F : BP Pos)
    (T : (Digits S κ → Rg (dims S κ)) → Plain S κ → Rg (dims S κ))
    (hT : ∀ y p, cnorm (T (decompose S κ y) p) ≤ 2 ^ shiftBits S κ) :
    keyLaw (outerSet S κ) (trimmed S κ) (outer_mem S κ) (decompose S κ) M mpk F T none ≤
      ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
  refine (keyLaw_none_le _ _ _ _ M mpk F T _ (core_subset S κ) (core_shift S κ T hT)).trans ?_
  have h4 : 4 * 2 ^ shiftBits S κ + 1 ≤ 2 ^ boxBits S κ := by
    have h2 := two_shift_le S κ; have := box_pow S κ; omega
  exact famAbort_le (boxBits S κ) (2 ^ shiftBits S κ) κ (two_pow_boxBits_le_q S κ)
    (one_le_boxBits S κ) h4 (reject_product S κ)

/-- The shifts of the real trapdoor of a binary `T` are within `2^{shiftBits}`. -/
theorem trap_shift (T : Matrix (Wb (dims S κ)) (Fin (scheme S κ).τ) (Rg (dims S κ)))
    (hT : ∀ w c, cnorm (T w c) ≤ 1) :
    ∀ y p, cnorm (realTrap (J := Jh (dims S κ)) T (decompose S κ y) p) ≤ 2 ^ shiftBits S κ := by
  intro y p
  have h := rowBnd_realTrap (J := Jh (dims S κ)) (norm S κ) T 1 hT (decompose S κ y)
    (fun ic => (norm S κ).nrm_digit _ _) p
  exact h.trans (real_shift S κ)


theorem trimmed_short : ∀ v ∈ trimmed S κ, RowBnd (norm S κ) v (2 ^ (boxBits S κ - 1)) := by
  intro v hv p
  rw [norm_eq]
  exact ((mem_famBall.mp hv) p).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))

theorem digit_short : ∀ y, RowBnd (norm S κ) (decompose S κ y) (2 ^ (boxBits S κ - 1)) := by
  intro y i
  have ht : E S κ ≤ boxBits S κ - 1 := by
    have := (E_le_unit S κ).trans (unit_le_volume S κ)
    have := sixteen_le_volume S κ
    unfold boxBits; omega
  exact (rowBnd_gadDec (norm S κ) y i).trans (pmono (δ_pow S κ) ht)

theorem witness_shift (p : MPK (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ))
    (c : Ciphertext (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ)) (F : BP (Pos κ))
    (hT : F.T ≤ κ) (x : Pos κ → ℕ)
    (zr : PrI (scheme S κ) (Pos κ) → Wb (dims S κ) → Bool) :
    ∀ y i, cnorm (simTrap (helpers S κ) p F
      (simKey (helpers S κ) p F c x (PublicRow.witness (progOf zr))) (decompose S κ y) i) ≤
        2 ^ shiftBits S κ := by
  intro y i
  have h1 : (norm S κ).nrm 1 ≤ 1 := cnorm_one_le (dims S κ)
  have hD := factor_lower S κ
  have hR := matBnd_simKey (N := norm S κ) (helpers S κ) h1 (by omega) p F c x
    (PublicRow.witness_bound (progBnd_progOf (norm S κ) h1 zr))
  exact (rowBnd_simTrap_closed (N := norm S κ) (helpers S κ) h1 hD p F hR
    (decompose S κ y) i).trans (sim_shift S κ hT)

end AdvancedCryptography.ExpLUT.Wide
