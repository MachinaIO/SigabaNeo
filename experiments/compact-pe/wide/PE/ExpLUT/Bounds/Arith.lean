import PE.ExpLUT.Dims

/-!
# Size bounds at `dims S κ`

All sizes of the instance at `dims S κ` are bounded by powers of two whose exponents are linear
in the **log-size** `E S κ = addr S + 16 + 4 ⌈log₂ (κ + 1)⌉` (`E ≤ unit S κ`, `E_le_unit`):

* `N ≤ 2^E`, `unit ≤ 2^E`, `K ≤ 2^{3E}`, `W ≤ 2^E`, `b ≤ 2^E`, `κ ≤ 2^E`, `m̄ ≤ 2^{5E}`,
  `gfac = 2KN ≤ 2^{5E}`;
* the cardinalities used by the bounds: `|KCol| ≤ 2^{8E}`, `|PIdx| ≤ 2^{8E}`.

The numbers are never evaluated: every statement is generic in `S` and `κ`, and the arithmetic
goes through exponents (`pmul`, `padd`, `pmono`).
-/

namespace AdvancedCryptography.ExpLUT.Bounds

open SigabaNeo.Lattices Dim

/-! ### Powers of two -/

theorem pmono {a α β : ℕ} (h : a ≤ 2 ^ α) (hαβ : α ≤ β) : a ≤ 2 ^ β :=
  h.trans (Nat.pow_le_pow_right (by norm_num) hαβ)

theorem pmul {a b α β : ℕ} (ha : a ≤ 2 ^ α) (hb : b ≤ 2 ^ β) : a * b ≤ 2 ^ (α + β) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem padd {a b α : ℕ} (ha : a ≤ 2 ^ α) (hb : b ≤ 2 ^ α) : a + b ≤ 2 ^ (α + 1) := by
  rw [pow_succ]; omega

theorem pconst {c α : ℕ} (hc : c ≤ 2 ^ α) : c ≤ 2 ^ α := hc

theorem self_le_two_pow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

/-! ### The log-size -/

/-- `addr S + 16`. -/
def X (S : ℕ) : ℕ := addr S + 16

/-- `⌈log₂ (κ + 1)⌉`. -/
def lc (κ : ℕ) : ℕ := Nat.clog 2 (κ + 1)

/-- **The log-size** `addr S + 16 + 4 ⌈log₂ (κ + 1)⌉`. -/
def E (S κ : ℕ) : ℕ := X S + 4 * lc κ

variable (S κ : ℕ)

theorem sixteen_le_X : 16 ≤ X S := Nat.le_add_left _ _

theorem unit_eq : unit S κ = X S * (κ + 1) := rfl

theorem volume_eq : volume S κ = unit S κ * E S κ := rfl

theorem succ_le_pow_lc : κ + 1 ≤ 2 ^ lc κ := Nat.le_pow_clog (by decide) _

theorem lc_le : lc κ ≤ κ := by
  rcases Nat.eq_zero_or_pos κ with h | h
  · subst h; simp [lc]
  · exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := κ))

theorem sixteen_le_E : 16 ≤ E S κ := by unfold E; have := sixteen_le_X S; omega

theorem X_le_E : X S ≤ E S κ := by unfold E; omega

theorem E_le_unit : E S κ ≤ unit S κ := by
  have h1 := lc_le κ
  have h2 := sixteen_le_X S
  unfold E; rw [unit_eq]
  nlinarith

theorem ringExp_le_E : ringExp S κ ≤ E S κ := by
  have h := lc_le (lc κ)
  unfold lc at h
  unfold ringExp E X lc; omega

theorem N_le : (dims S κ).N ≤ 2 ^ E S κ :=
  Nat.pow_le_pow_right (by norm_num) (ringExp_le_E S κ)

theorem unit_le_pow : unit S κ ≤ 2 ^ E S κ := by
  rw [unit_eq]
  refine pmono (pmul (self_le_two_pow (X S)) (succ_le_pow_lc κ)) ?_
  unfold E; omega

/-- A quadratic in the address bound still fits in one exponential. -/
theorem sq_addr (b : ℕ) : (b + 16)^2 ≤ 2^(b+8) := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [show b + 1 + 8 = b + 8 + 1 by omega, pow_succ 2 (b + 8)]
    nlinarith [Nat.zero_le b, Nat.zero_le (b ^ 2)]

theorem room : 16 * unit S κ ≤ volume S κ := by
  rw [volume_eq, Nat.mul_comm 16]
  exact Nat.mul_le_mul_left _ (sixteen_le_E S κ)

/-- Keep the modulus bit length and the ring dimension in the same
logarithmic envelope. -/
theorem K_tight : (dims S κ).K ≤ 2 ^ E S κ := by
  have hu : unit S κ ≤ X S * 2 ^ lc κ := by
    rw [unit_eq]
    exact Nat.mul_le_mul_left _ (succ_le_pow_lc κ)
  have he := (E_le_unit S κ).trans hu
  have hs : X S * X S ≤ 2 ^ (addr S + 8) := by
    simpa only [X,pow_two] using sq_addr (addr S)
  show 8 * (unit S κ * E S κ) ≤ _
  calc
    _ ≤ 8 * ((X S * 2 ^ lc κ) * (X S * 2 ^ lc κ)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hu he)
    _ = 8 * (X S * X S * (2 ^ lc κ * 2 ^ lc κ)) := by ring
    _ ≤ _ := pmono (pmul (pconst (show 8 ≤ 2^3 by decide)) (pmul hs
      (pmul (le_refl (2 ^ lc κ)) (le_refl (2 ^ lc κ))))) (by unfold E X; omega)

theorem gfac_tight : (setting (dims S κ)).gfac ≤ 2 ^ (2 * E S κ) := by
  have hlt : 1 + ringExp S κ ≤ E S κ := by
    have h := lc_le (lc κ)
    unfold lc at h
    unfold ringExp E X lc; omega
  rw [Setting.gfac, setting_digitBound, mul_one]
  show 2 * (dims S κ).K * (2 ^ ringExp S κ) ≤ _
  exact pmono (pmul (pmul (pconst (show 2 ≤ 2^1 by decide)) (K_tight S κ))
    (le_refl (2 ^ ringExp S κ))) (by omega)


theorem K_le : (dims S κ).K ≤ 2 ^ (3 * E S κ) := by
  show 8 * (unit S κ * E S κ) ≤ _
  have hu := unit_le_pow S κ
  have h16 := sixteen_le_E S κ
  have he := (E_le_unit S κ).trans hu
  refine pmono (pmul (pconst (show 8 ≤ 2 ^ 10 by norm_num)) (pmul hu he)) ?_
  omega

theorem addr_le_pow : addr S ≤ 2 ^ E S κ :=
  pmono (self_le_two_pow _) (by unfold E X; omega)

theorem W_le : 2 ^ addr S ≤ 2 ^ E S κ := Nat.pow_le_pow_right (by norm_num) (by unfold E X; omega)

theorem kappa_le : κ ≤ 2 ^ E S κ := by
  have := succ_le_pow_lc κ
  exact pmono (show κ ≤ 2 ^ lc κ by omega) (by unfold E; omega)

theorem mb_le : (dims S κ).mb ≤ 2 ^ (5 * E S κ) := by
  show 3 * (2 ^ ringExp S κ * modBits S κ) + 408 * unit S κ ≤ _
  have h16 := sixteen_le_E S κ
  have hN := N_le S κ
  have hK := K_le S κ
  have hu := unit_le_pow S κ
  have h1 : 3 * (2 ^ ringExp S κ * modBits S κ) ≤ 2 ^ (2 + (E S κ + 3 * E S κ)) :=
    pmul (pconst (by norm_num)) (pmul hN hK)
  have h2 : 408 * unit S κ ≤ 2 ^ (9 + E S κ) := pmul (pconst (by norm_num)) hu
  exact pmono (padd h1 (pmono h2 (by omega))) (by omega)

theorem gfac_le : (setting (dims S κ)).gfac ≤ 2 ^ (5 * E S κ) := by
  rw [Setting.gfac, setting_digitBound, mul_one]
  show 2 * (dims S κ).K * (dims S κ).N ≤ _
  have h16 := sixteen_le_E S κ
  exact pmono (pmul (pmul (pconst (show 2 ≤ 2 ^ 1 by norm_num)) (K_le S κ)) (N_le S κ))
    (by omega)

theorem two_le_gfac (D : Dims) : 2 ≤ (setting D).gfac := by
  rw [Setting.gfac, setting_digitBound, mul_one]
  show 2 ≤ 2 * D.K * D.N
  have := D.hK
  have := D.N_pos
  nlinarith

theorem one_le_W (D : Dims) : 1 ≤ (setting D).E.W := Nat.one_le_two_pow

/-! ### Cardinalities -/

theorem card_KCol (D : Dims) :
    Fintype.card (KCol (Wb D) (Jh D) (setting D).τ (setting D).E.W) =
      2 ^ D.b * (D.mb + D.K) + (2 ^ D.b * (D.b * 2 * (2 * D.K)) + 2 * D.K) := by
  repeat (first | rw [Fintype.card_sum] | rw [Fintype.card_prod])
  repeat rw [Fintype.card_fin]
  simp only [setting_τ, setting_W]

theorem card_PIdx (D : Dims) :
    Fintype.card (PIdx (Wb D) (Jh D) (setting D).τ (setting D).E.W) =
      2 ^ D.b * D.mb + (2 ^ D.b * (D.b * 2 * (2 * D.K)) + 2 * D.K) := by
  repeat (first | rw [Fintype.card_sum] | rw [Fintype.card_prod])
  repeat rw [Fintype.card_fin]
  simp only [setting_τ, setting_W]

theorem card_KCol_le :
    Fintype.card (KCol (Wb (dims S κ)) (Jh (dims S κ)) (setting (dims S κ)).τ
      (setting (dims S κ)).E.W) ≤ 2 ^ (8 * E S κ) := by
  rw [card_KCol]
  have h16 := sixteen_le_E S κ
  have hW := W_le S κ
  have hK := K_le S κ
  have hm := mb_le S κ
  have hb := addr_le_pow S κ
  change 2 ^ addr S * ((dims S κ).mb + (dims S κ).K) +
    (2 ^ addr S * (addr S * 2 * (2 * (dims S κ).K)) + 2 * (dims S κ).K) ≤ _
  have h1 : 2 ^ addr S * ((dims S κ).mb + (dims S κ).K) ≤ 2 ^ (E S κ + (5 * E S κ + 1)) :=
    pmul hW (padd hm (pmono hK (by omega)))
  have h2 : 2 ^ addr S * (addr S * 2 * (2 * (dims S κ).K)) ≤
      2 ^ (E S κ + (E S κ + 1 + (1 + 3 * E S κ))) :=
    pmul hW (pmul (pmul hb (pconst (show 2 ≤ 2 ^ 1 by norm_num)))
      (pmul (pconst (show 2 ≤ 2 ^ 1 by norm_num)) hK))
  have h3 : 2 * (dims S κ).K ≤ 2 ^ (1 + 3 * E S κ) :=
    pmul (pconst (show 2 ≤ 2 ^ 1 by norm_num)) hK
  refine pmono (padd (pmono h1 (show _ ≤ 7 * E S κ by omega))
    (pmono (padd (pmono h2 (show _ ≤ 6 * E S κ by omega)) (pmono h3 (by omega))) (by omega)))
    (by omega)

theorem card_PIdx_le :
    Fintype.card (PIdx (Wb (dims S κ)) (Jh (dims S κ)) (setting (dims S κ)).τ
      (setting (dims S κ)).E.W) ≤ 2 ^ (8 * E S κ) := by
  refine le_trans ?_ (card_KCol_le S κ)
  rw [card_PIdx, card_KCol]
  have := Nat.mul_le_mul_left (2 ^ (dims S κ).b) (Nat.le_add_right (dims S κ).mb (dims S κ).K)
  omega

/-- `|ℤ_q[X]/(X^n + 1)| ≤ 2^{Kn}` for `q ≤ 2^K`. -/
theorem card_negacyclic_le {q : ℕ} [NeZero q] (n K : ℕ) (hq : q ≤ 2 ^ K) :
    Fintype.card (Cslib.Negacyclic (ZMod q) n) ≤ 2 ^ (K * n) := by
  rw [Fintype.card_congr (Cslib.Negacyclic.coeffsEquiv (R := ZMod q) (n := n)), Fintype.card_fun,
    ZMod.card, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left hq _

theorem card_Rg_le (D : Dims) : Fintype.card (Rg D) ≤ 2 ^ (D.K * D.N) :=
  card_negacyclic_le _ _ D.q_le

end AdvancedCryptography.ExpLUT.Bounds
