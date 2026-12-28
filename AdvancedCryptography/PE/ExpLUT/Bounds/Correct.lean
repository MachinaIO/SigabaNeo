import PE.ExpLUT.Bounds.Noise
import PE.ExpLUT.Samplers
import PE.ExpLUT.Predicate
import SigabaNeoStd.Lattices.Decode

/-!
# Correctness at `dims S κ` (Theorem 1, with the laws of `Samplers`)

At `D = dims S κ`, `κ = t + 1`, with the laws `χT` (binary trapdoor), `χs = χe` (`CBD(16)`),
`χfl` (flooding below `2^{floodBits}`), the key boxes `Big`/`Small` and the decomposition `dec`
of `PE.ExpLUT.Samplers`, the encryption width `w = S` and the decoder `decodeD` (the constant
coefficient, `SigabaNeo.Lattices.decodeBit`):

* `normD`: the centered coefficient norm on `setting D`; `lemma8D`: Lemma 8;
* `abort_le`: one try of key generation aborts with probability at most `2^{−κ}` for every
  trapdoor whose shifts are within `2^{shiftBits}` (the real one, `realTrap_shift`, and the
  simulated one of Lemma 11, `sim_shift_le`), and both are covered by the boxes (`covered`);
* **`decrypt_fail_le_at`**: for an authorized pair (`Growing.output = false`) and every message
  `μ`, for every output of `Setup`, decryption with a fresh key and a fresh ciphertext fails with
  probability at most `2^{−κ}` (an abort of key generation counts as a failure);
* **`correct_fail_le`**: the same averaged over `Setup` (`corrExp`).
-/

namespace AdvancedCryptography.ExpLUT.Bounds

open SigabaNeo.Lattices Cslib Dim Samplers Predicate AdvancedCryptography.PE.BranchingProgram
open scoped ENNReal

variable (D : Dims)

/-- The centered coefficient norm on `setting D`. -/
noncomputable def normD : NormSpec (setting D) :=
  cnormSpec D.e D.b ((2 : ZMod D.q) ^ (D.K - D.b)) (two_pow_mul_two_pow_sub_mersenne D.hb)
    D.N_pos D.W_dvd D.hlt D.h2 D.q_le

theorem normD_nrm (a : Rg D) : (normD D).nrm a = cnorm a := rfl

/-- Lemma 8 for `setting D`. -/
theorem lemma8D : Lemma8 (setting D) := lemma8_canon _ _ _ _ _

/-- **The decoder**: the constant coefficient, thresholded. -/
def decodeD : Rg D → Bool := decodeBit D.N_pos

theorem cnorm_one_le : cnorm (1 : Rg D) ≤ 1 := by
  rw [cnorm_le_iff]; intro j
  show zabs ((1 : Rg D).coeffs j) ≤ 1
  change zabs (if (j : ℕ) = 0 then (1 : ZMod D.q) else 0) ≤ 1
  split_ifs
  · exact zabs_one_le
  · simp [zabs_zero]

theorem cnorm_msgR_le (μ : Bool) : cnorm (msgR D μ) ≤ 1 := by
  unfold msgR; split_ifs
  · exact cnorm_one_le D
  · simp [cnorm_zero]

theorem half_cast : ((D.q / 2 : ℕ) : ZMod D.q) + 1 = 2 ^ (D.K - 1) := by
  have hK := D.K_pos
  have h1 : 1 ≤ 2 ^ (D.K - 1) := Nat.one_le_two_pow
  have hq : D.q / 2 = 2 ^ (D.K - 1) - 1 := by
    show (2 ^ D.K - 1) / 2 = _
    have : 2 ^ D.K = 2 * 2 ^ (D.K - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  rw [hq, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_add_cancel]

/-- `⌊q/2⌉ μ` is the encoding `μ ⌊q/2⌋` of `decodeBit` plus `μ`. -/
theorem half_msgR (μ : Bool) :
    half D * msgR D μ = algebraMap (ZMod D.q) (Rg D) (encodeBit D.q μ) + msgR D μ := by
  unfold half msgR encodeBit
  cases μ
  · simp
  · simp only [ite_true, mul_one]
    rw [← half_cast D, map_add, map_one]

/-- **Decoding is exact** within `C` when `4 (C + 1) + 2 < q`. -/
theorem decodeD_ok (μ : Bool) (C : ℕ) (hC : 4 * (C + 1) + 2 < D.q) (e : Rg D) (he : cnorm e ≤ C) :
    decodeD D (half D * msgR D μ + e) = μ := by
  rw [half_msgR, add_assoc]
  unfold decodeD
  apply decodeBit_encodeBit_add
  have hc : cnorm (msgR D μ + e) ≤ C + 1 :=
    (cnorm_add_le _ _).trans (by have := cnorm_msgR_le D μ; omega)
  have h0 : zabs ((msgR D μ + e).coeffs ⟨0, D.N_pos⟩) ≤ C + 1 :=
    (zabs_coeffs_le_cnorm _ _).trans hc
  have h1 : |((msgR D μ + e).coeffs ⟨0, D.N_pos⟩).valMinAbs| =
      ((zabs ((msgR D μ + e).coeffs ⟨0, D.N_pos⟩) : ℕ) : ℤ) := by
    simp only [zabs, Int.natCast_natAbs]
  rw [h1]
  have : 4 * zabs ((msgR D μ + e).coeffs ⟨0, D.N_pos⟩) + 2 < D.q := by omega
  exact_mod_cast this

/-- **The abort probability of `keyLaw`** (generic): at most `1 − |Inner| / |Big|` for an inner box
whose shifts by the trapdoor stay in the small box. Stated generically, so that the instances of
`keyLaw` are never re-synthesized at concrete types. -/
theorem keyLaw_none_le {R : Type*} [CommRing R] [DecidableEq R] {S : Setting R} {Wb J Pos : Type*}
    [Fintype Wb] [Fintype J] (Big Small : Finset (PIdx Wb J S.τ S.E.W → R)) (hBig : Big.Nonempty)
    (dec : (Fin S.E.W → R) → ZIdx S.τ S.E.W → R) (M : HelperMap S J) (mpk : MPK S Wb J Pos)
    (F : BP Pos) (T : (ZIdx S.τ S.E.W → R) → PIdx Wb J S.τ S.E.W → R)
    (Inner : Finset (PIdx Wb J S.τ S.E.W → R)) (hIn : Inner ⊆ Big)
    (hInner : ∀ p ∈ Inner, ∀ y, p - T (dec y) ∈ Small) :
    keyLaw Big Small hBig dec M mpk F T none ≤ ((Big.card - Inner.card : ℕ) : ℝ≥0∞) / Big.card :=
  boxSample_none_le Big hBig Small _ dec T _ Inner hIn hInner

/-- A `CBD(η)` coefficient has centered absolute value at most `η` (generic in `q`). -/
theorem cbd_coeff_le {q : ℕ} [NeZero q] (η : ℕ) (z : ZMod q)
    (hz : z ∈ (ModuleLWE.coeffLaw q (.cbd η)).support) : zabs z ≤ η := by
  unfold ModuleLWE.coeffLaw at hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨ab, -, rfl⟩ := hz
  rw [← Int.cast_sub]
  refine (zabs_intCast_le (q := q) _).trans ?_
  have h1 := Finset.card_le_univ (Finset.univ.filter fun i => ab.1 i)
  have h2 := Finset.card_le_univ (Finset.univ.filter fun i => ab.2 i)
  simp only [Fintype.card_fin] at h1 h2
  omega

/-- Every coordinate of a vector of `CBD(η)` coefficients is at most `η` (generic). -/
theorem cbd_pi_le {q n : ℕ} [NeZero q] {η : ℕ} (v : Fin n → ZMod q)
    (hv : v ∈ (Cslib.Probability.PMF.pi fun _ : Fin n => ModuleLWE.coeffLaw q (.cbd η)).support) (j : Fin n) :
    zabs (v j) ≤ η :=
  cbd_coeff_le η _ ((Cslib.Probability.PMF.mem_support_pi_iff _ v).mp hv j)

/-- **Decryption failure at `D`** (generic in `D`, so that no instance is synthesized at a concrete
`dims S κ`): bounded by the abort probability of `keyLaw`, whenever the decoding margin holds. -/
theorem decrypt_fail_le_D {Pos : Type} [Fintype Pos] [DecidableEq Pos] {w : ℕ}
    (mpk : MPK (setting D) (Wb D) (Jh D) Pos) (F : BP Pos) (hF : F.WF (setting D).E.W)
    (hw : F.w = w) (x : Pos → ℕ) (hx : ∀ t, x t < F.nsym) (hFx : F.eval x = 0) (μ : Bool)
    {χs χ χfl : PMF (Rg D)} {Bχ Bfl K : ℕ} (hD : 1 ≤ (setting D).gfac)
    (hχ : ∀ a ∈ χ.support, cnorm a ≤ Bχ) (hfl : ∀ a ∈ χfl.support, cnorm a ≤ Bfl)
    (Big Small : Finset (PIdx (Wb D) (Jh D) (setting D).τ (setting D).E.W → Rg D))
    (hBig : Big.Nonempty)
    (dec : (Fin (setting D).E.W → Rg D) → ZIdx (setting D).τ (setting D).E.W → Rg D)
    (hdec : ∀ y, gadZ (dec y) = y)
    (T : (ZIdx (setting D).τ (setting D).E.W → Rg D) → PIdx (Wb D) (Jh D) (setting D).τ
      (setting D).E.W → Rg D) (hT : GoodTrap (helperMap D) mpk F T)
    (hcov : ∀ x ∈ Small, ∀ y, x + T (dec y) ∈ Big)
    (hSmall : ∀ v ∈ Small, RowBnd (normD D) v K) (hdecK : ∀ y, RowBnd (normD D) (dec y) K)
    (hmargin : 4 * (corrBound (setting D) (Wb D) (Jh D) F.T Bχ Bfl K + 1) + 2 < D.q)
    {ε : ℝ≥0∞} (hε : keyLaw Big Small hBig dec (helperMap D) mpk F T none ≤ ε) :
    ((keyLaw Big Small hBig dec (helperMap D) mpk F T).bind fun o =>
        (encLaw (setting D) (Wb D) (Jh D) Pos χs χ χfl (helperMap D) w (half D) mpk x
            (msgR D μ)).map fun ct =>
          decide (decrypt (decodeD D) (helperMap D) mpk F (keyOfOutput o) ct = μ)) false ≤ ε :=
  (decrypt_fail_le (normD D) (lemma8D D) (helperMap D) (half D) mpk F hF hw x hx hFx (msgR D μ)
    hD hχ hfl Big Small hBig dec hdec T hT hcov hSmall hdecK (decodeD D) μ
    fun e he => decodeD_ok D μ _ hmargin e he).trans hε

/-- A `CBD(η)` ring element at `D` has centered norm at most `η` (generic in `D`). -/
theorem cbdRingLaw_short (η : ℕ) : ∀ a ∈ (cbdRingLaw D η).support, cnorm a ≤ η := by
  intro a ha
  rw [cbdRingLaw_eq, PMF.mem_support_map_iff] at ha
  obtain ⟨v, hv, rfl⟩ := ha
  rw [cnorm_le_iff]; intro j
  rw [Negacyclic.coeffs_ofCoeffs]
  exact cbd_pi_le v hv j

/-! ### The key boxes at `dims S κ` -/

variable (S κ : ℕ)

theorem one_le_boxBits : 1 ≤ boxBits S κ := by
  have := sixteen_le_unit S κ; unfold boxBits; nlinarith

theorem shift_lt_box : shiftBits S κ + 3 ≤ boxBits S κ - 1 := by
  have := sixteen_le_unit S κ
  have h : 128 * unit S κ ^ 2 + 4 ≤ 256 * unit S κ ^ 2 := by nlinarith
  unfold shiftBits boxBits; omega

theorem two_shift_le : 2 * 2 ^ shiftBits S κ + 2 ≤ 2 ^ (boxBits S κ - 1) := by
  have h : 2 ^ (shiftBits S κ + 3) ≤ 2 ^ (boxBits S κ - 1) :=
    Nat.pow_le_pow_right (by norm_num) (shift_lt_box S κ)
  have e : 2 ^ (shiftBits S κ + 3) = 8 * 2 ^ shiftBits S κ := by rw [pow_add]; ring
  have : 1 ≤ 2 ^ shiftBits S κ := Nat.one_le_two_pow
  omega

theorem box_pow : 2 ^ boxBits S κ = 2 * 2 ^ (boxBits S κ - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel (one_le_boxBits S κ)]

/-- **Coverage**: a trapdoor with shifts within `2^{shiftBits}` maps the small box into the big one. -/
theorem covered (T : (ZI (dims S κ) → Rg (dims S κ)) → PI (dims S κ) → Rg (dims S κ))
    (hT : ∀ y p, cnorm (T (dec S κ y) p) ≤ 2 ^ shiftBits S κ) :
    ∀ x ∈ Small S κ, ∀ y, x + T (dec S κ y) ∈ Big S κ := by
  intro x hx y
  have h2 := two_shift_le S κ
  refine famBall_subset_big (boxBits S κ) (two_pow_boxBits_le_q S κ) (one_le_boxBits S κ) ?_
  exact famBall_mono (by omega) (add_mem_famBall hx (hT y))

theorem inner_sub_big : Inner S κ ⊆ Big S κ :=
  (famBall_mono (by omega)).trans
    (famBall_subset_big (boxBits S κ) (two_pow_boxBits_le_q S κ) (one_le_boxBits S κ))

theorem inner_shift (T : (ZI (dims S κ) → Rg (dims S κ)) → PI (dims S κ) → Rg (dims S κ))
    (hT : ∀ y p, cnorm (T (dec S κ y) p) ≤ 2 ^ shiftBits S κ) :
    ∀ p ∈ Inner S κ, ∀ y, p - T (dec S κ y) ∈ Small S κ := by
  intro p hp y
  have h2 := two_shift_le S κ
  exact famBall_mono (by omega) (sub_mem_famBall hp (hT y))

theorem abort_prod :
    Fintype.card (PI (dims S κ)) * (dims S κ).N * (4 * 2 ^ shiftBits S κ + 1) * 2 ^ κ ≤
      2 ^ boxBits S κ := by
  have hE := E_le_unit S κ
  have hu := sixteen_le_unit S κ
  have h4 : 4 * 2 ^ shiftBits S κ + 1 ≤ 2 ^ (shiftBits S κ + 3) := by
    have e : 2 ^ (shiftBits S κ + 3) = 8 * 2 ^ shiftBits S κ := by rw [pow_add]; ring
    have : 1 ≤ 2 ^ shiftBits S κ := Nat.one_le_two_pow
    omega
  have hX := sixteen_le_X S
  have hk : 2 ^ κ ≤ 2 ^ unit S κ := Nat.pow_le_pow_right (by norm_num) (by rw [unit_eq]; nlinarith)
  refine (pmul (pmul (pmul (card_PIdx_le S κ) (N_le S κ)) h4) hk).trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  unfold shiftBits boxBits
  nlinarith

/-- **The abort probability** of one try of key generation: at most `2^{−κ}` for every trapdoor with
shifts within `2^{shiftBits}`. -/
theorem abort_le (M : HelperMap (setting (dims S κ)) (Jh (dims S κ))) {Pos : Type}
    (mpk : MPK (setting (dims S κ)) (Wb (dims S κ)) (Jh (dims S κ)) Pos) (F : BP Pos)
    (T : (ZI (dims S κ) → Rg (dims S κ)) → PI (dims S κ) → Rg (dims S κ))
    (hT : ∀ y p, cnorm (T (dec S κ y) p) ≤ 2 ^ shiftBits S κ) :
    keyLaw (Big S κ) (Small S κ) (Big_nonempty S κ) (dec S κ) M mpk F T none ≤
      ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
  refine (keyLaw_none_le _ _ _ _ M mpk F T _ (inner_sub_big S κ) (inner_shift S κ T hT)).trans ?_
  have h4 : 4 * 2 ^ shiftBits S κ + 1 ≤ 2 ^ boxBits S κ := by
    have h2 := two_shift_le S κ; have := box_pow S κ; omega
  exact famAbort_le (boxBits S κ) (2 ^ shiftBits S κ) κ (two_pow_boxBits_le_q S κ)
    (one_le_boxBits S κ) h4 (abort_prod S κ)

/-- The shifts of the real trapdoor of a binary `T` are within `2^{shiftBits}`. -/
theorem realTrap_shift (T : Matrix (Wb (dims S κ)) (Fin (setting (dims S κ)).τ) (Rg (dims S κ)))
    (hT : ∀ w c, cnorm (T w c) ≤ 1) :
    ∀ y p, cnorm (realTrap (J := Jh (dims S κ)) T (dec S κ y) p) ≤ 2 ^ shiftBits S κ := by
  intro y p
  have h := rowBnd_realTrap (J := Jh (dims S κ)) (normD (dims S κ)) T 1 hT (dec S κ y)
    (fun ic => (normD (dims S κ)).nrm_digit _ _) p
  exact h.trans (real_shift_le S κ)

theorem bitLaw_short : ∀ a ∈ (χT S κ).support, cnorm a ≤ 1 := by
  intro a ha
  rw [χT, bitLaw, PMF.mem_support_map_iff] at ha
  obtain ⟨b, -, rfl⟩ := ha
  cases b
  · rw [show (bitVal false : Rg (dims S κ)) = 0 from rfl, cnorm_zero]; exact Nat.zero_le _
  · exact cnorm_one_le _

theorem cbd_short : ∀ a ∈ (χe S κ).support, cnorm a ≤ 16 :=
  cbdRingLaw_short (dims S κ) (eta S κ)

theorem flood_short : ∀ a ∈ (χfl S κ).support, cnorm a ≤ 2 ^ floodBits S κ := by
  intro a ha
  rw [χfl, floodRing, PMF.mem_support_map_iff] at ha
  obtain ⟨T, -, rfl⟩ := ha
  rw [cnorm_le_iff]; intro j
  rw [Negacyclic.coeffs_ofCoeffs, ← Int.cast_natCast]
  refine (zabs_intCast_le (q := (dims S κ).q) ((T j : ℕ) : ℤ)).trans ?_
  rw [Int.natAbs_natCast]
  exact (T j).isLt.le

theorem small_short : ∀ v ∈ Small S κ, RowBnd (normD (dims S κ)) v (2 ^ (boxBits S κ - 1)) := by
  intro v hv p
  rw [normD_nrm]
  exact ((mem_famBall.mp hv) p).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))

theorem dec_short : ∀ y, RowBnd (normD (dims S κ)) (dec S κ y) (2 ^ (boxBits S κ - 1)) :=
  fun _ _ => ((normD (dims S κ)).nrm_digit _ _).trans Nat.one_le_two_pow

theorem dec_gadZ : ∀ y, gadZ (dec S κ y) = y := decK_gadZ _

/-! ### Correctness -/

section Correct

variable {S} (hS : 0 < S) {t : ℕ} (F : LayeredProgram (Symbol w8) S t)
  (x : Growing.Attribute (t + 1))

/-- **Correctness, for every output of `Setup`**: for an authorized pair and every message `μ`,
one key (one try of box rejection, an abort counts as a failure) and one ciphertext decrypt to
`μ` except with probability at most `2^{−κ}`. -/
theorem decrypt_fail_le_at (hauth : Growing.output hS (t + 1) F x = false) (μ : Bool)
    (v : MPK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos (t + 1)) ×
      MSK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos (t + 1)))
    (hv : v ∈ (setupLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1)))
      (Pos (t + 1)) (χT S (t + 1))).support) :
    ((keyLaw (Big S (t + 1)) (Small S (t + 1)) (Big_nonempty S (t + 1)) (dec S (t + 1))
        (helperMap (dims S (t + 1))) v.1 (bp hS F) (realTrap v.2.T)).bind fun o =>
      (encLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos (t + 1))
          (χs S (t + 1)) (χe S (t + 1)) (χfl S (t + 1)) (helperMap (dims S (t + 1))) S
          (half (dims S (t + 1))) v.1 (attr x) (msgR (dims S (t + 1)) μ)).map fun ct =>
        decide (decrypt (decodeD (dims S (t + 1))) (helperMap (dims S (t + 1))) v.1 (bp hS F)
          (keyOfOutput o) ct = μ)) false ≤ ((2 : ℝ≥0∞) ^ (t + 1))⁻¹ := by
  obtain ⟨hmpk, htrap, hbin⟩ := mem_support_setupLaw hv
  have hTs : ∀ y p, cnorm (realTrap (J := Jh (dims S (t + 1))) v.2.T (dec S (t + 1) y) p) ≤
      2 ^ shiftBits S (t + 1) :=
    realTrap_shift S (t + 1) v.2.T fun w c => bitLaw_short S (t + 1) _ (hbin w c)
  have hgood : GoodTrap (helperMap (dims S (t + 1))) v.1 (bp hS F) (realTrap v.2.T) :=
    realTrap_good _ _ _ _ htrap
  have hFx : (bp hS F).eval (attr x) = 0 := (eval_bp_eq_zero_iff hS F x).mpr hauth
  exact decrypt_fail_le_D (dims S (t + 1)) v.1 (bp hS F) (bp_wf hS F) rfl (attr x)
    (attr_lt_nsym hS F x) hFx μ (by have := two_le_gfac (dims S (t + 1)); omega)
    (cbd_short S (t + 1)) (flood_short S (t + 1)) _ _ (Big_nonempty S (t + 1)) (dec S (t + 1))
    (dec_gadZ S (t + 1)) _ hgood (covered S (t + 1) _ hTs) (small_short S (t + 1))
    (dec_short S (t + 1)) (decryption_margin S (t + 1) le_rfl)
    (abort_le S (t + 1) (helperMap _) v.1 (bp hS F) _ hTs)

/-- **The correctness experiment**: `Setup`, `KeyGen` (one try), `Enc` of `μ`, `Dec`; `true` when
decryption returns `μ`. -/
noncomputable def corrExp (μ : Bool) : PMF Bool :=
  (setupLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos (t + 1))
      (χT S (t + 1))).bind fun v =>
    (keyLaw (Big S (t + 1)) (Small S (t + 1)) (Big_nonempty S (t + 1)) (dec S (t + 1))
        (helperMap (dims S (t + 1))) v.1 (bp hS F) (realTrap v.2.T)).bind fun o =>
      (encLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos (t + 1))
          (χs S (t + 1)) (χe S (t + 1)) (χfl S (t + 1)) (helperMap (dims S (t + 1))) S
          (half (dims S (t + 1))) v.1 (attr x) (msgR (dims S (t + 1)) μ)).map fun ct =>
        decide (decrypt (decodeD (dims S (t + 1))) (helperMap (dims S (t + 1))) v.1 (bp hS F)
          (keyOfOutput o) ct = μ)

/-- **Correctness**: for an authorized pair and every message, the correctness experiment fails
with probability at most `2^{−κ}`, `κ = t + 1`. -/
theorem correct_fail_le (hauth : Growing.output hS (t + 1) F x = false) (μ : Bool) :
    corrExp hS F x μ false ≤ ((2 : ℝ≥0∞) ^ (t + 1))⁻¹ := by
  unfold corrExp
  rw [PMF.bind_apply]
  calc ∑' v, _ ≤ ∑' v, (setupLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1)))
          (Jh (dims S (t + 1))) (Pos (t + 1)) (χT S (t + 1))) v * ((2 : ℝ≥0∞) ^ (t + 1))⁻¹ := by
        refine tsum_le_tsum fun v => ?_
        by_cases hv : v ∈ (setupLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1)))
          (Jh (dims S (t + 1))) (Pos (t + 1)) (χT S (t + 1))).support
        · exact mul_le_mul_right (decrypt_fail_le_at hS F x hauth μ v hv) _
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hv]
    _ = ((2 : ℝ≥0∞) ^ (t + 1))⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Correct

end AdvancedCryptography.ExpLUT.Bounds
