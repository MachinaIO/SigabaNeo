import PE.ExpLUT.Bounds.Noise
import PE.ExpLUT.Samplers
import PE.ExpLUT.Predicate
import SigabaNeoStd.Lattices.Decode

/-!
# Decoder and noise bounds for ExpLUT

The decoder is exact in the decryption margin. The sampler support
bounds here cover setup, CBD encryption noise and flooding. Gaussian
secret keys are bounded in `MP12.Finite`.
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

/-- A `CBD(η)` ring element at `D` has centered norm at most `η` (generic in `D`). -/
theorem cbdRingLaw_short (η : ℕ) : ∀ a ∈ (cbdRingLaw D η).support, cnorm a ≤ η := by
  intro a ha
  rw [cbdRingLaw_eq, PMF.mem_support_map_iff] at ha
  obtain ⟨v, hv, rfl⟩ := ha
  rw [cnorm_le_iff]; intro j
  rw [Negacyclic.coeffs_ofCoeffs]
  exact cbd_pi_le v hv j

variable (S κ : ℕ)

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

end AdvancedCryptography.ExpLUT.Bounds
