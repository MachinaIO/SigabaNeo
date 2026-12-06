import PE.Impl.ExpLUT.Asymptotic.Noise
import PE.Impl.ExpLUT.Prog.KeyBoxW
import PE.Impl.ExpLUT.Prog.EncSamplers

/-! # Sampler support, trapdoor coverage and rejection at every index -/

namespace AdvancedEncryption.ExpLUT.Asymptotic

open SigabaNeo SigabaNeo.Lattices Prog Cslib Cslib.Probability Matrix
open scoped ENNReal

noncomputable irreducible_def keyBox (n : ℕ) : KeyBoxes (dims n) := kbOf (dims n) (boxBits n) (key_bounds n).1 (acceptRadius n)

noncomputable def norm (D : Dims) : NormSpec (setting D) :=
  cnormSpec D.e D.b _ (two_pow_mul_two_pow_sub_mersenne D.hb) D.N_pos D.W_dvd D.hlt D.h2 D.q_le

theorem nrm (D : Dims) (a : Rg D) : (norm D).nrm a = cnorm a := rfl

theorem bin_short (D : Dims) (a : Rg D) (ha : a ∈ (χbin D).support) : cnorm a ≤ 1 := by
  simp only [χbin, PMF.mem_support_map_iff] at ha
  obtain ⟨u, -, rfl⟩ := ha
  split_ifs
  · rw [cnorm_le_iff]; intro i
    change zabs (if (i : ℕ) = 0 then (1 : ZMod D.q) else 0) ≤ 1
    split_ifs
    · exact zabs_one_le
    · simp [zabs_zero]
  · simp [cnorm_zero]

theorem cbd_short (D : Dims) (a : Rg D) (ha : a ∈ (cbdR D 16).support) : cnorm a ≤ 16 := by
  simp only [cbdR, ringLawD, PMF.mem_support_map_iff] at ha
  obtain ⟨v, hv, rfl⟩ := ha
  rw [cnorm_le_iff]; intro j
  have he := (Cslib.Probability.PMF.mem_support_pi_iff _ v).mp hv j
  simp only [ModuleLWE.coeffLaw, PMF.mem_support_map_iff] at he
  obtain ⟨ab, -, he⟩ := he
  rw [Negacyclic.coeffs_ofCoeffs, ← he, ← Int.cast_sub]
  refine (zabs_intCast_le (q := D.q) _).trans ?_
  have h1 := Finset.card_le_univ (Finset.univ.filter fun i => ab.1 i)
  have h2 := Finset.card_le_univ (Finset.univ.filter fun i => ab.2 i)
  simp only [Fintype.card_fin] at h1 h2
  omega

theorem flood_short (D : Dims) (e : ℕ) (a : Rg D) (ha : a ∈ (floodR D e).support) : cnorm a ≤ 2^e := by
  simp only [floodR, PMF.mem_support_map_iff] at ha
  obtain ⟨T, -, rfl⟩ := ha
  rw [cnorm_le_iff]; intro j
  rw [Negacyclic.coeffs_ofCoeffs, ← Int.cast_natCast]
  exact (zabs_intCast_le (q := D.q) ((T j : ℕ) : ℤ)).trans (by simpa using (T j).isLt.le)

theorem real_shift (n : ℕ) (T : Matrix (Wb (dims n)) (Fin (dims n).K) (Rg (dims n)))
    (hT : ∀ w c, cnorm (T w c) ≤ 1) (y : Fin (setting (dims n)).E.W → Rg (dims n))
    (p : PIdxD (dims n)) :
    cnorm (realTrap (J := Jh (dims n)) T (gadDec (S := setting (dims n)) y) p) ≤ 2 ^ shiftBits n := by
  have h := rowBnd_realTrap (J := Jh (dims n)) (norm (dims n)) T 1 hT
    (gadDec y) (fun ic => (norm _).nrm_digit _ _) p
  refine h.trans ?_
  change (dims n).K * ((dims n).N * 1) ≤ _
  rw [mul_one]
  exact (Params.pow_mul_le' (gadget_bits_le n) (degree_bits_le n) rfl).trans
    (Params.pow_le_pow' (by unfold shiftBits; omega))

theorem box_room (n : ℕ) : 2 * 2^shiftBits n + 2 ≤ 2 ^ (boxBits n - 1) := by
  have h := Params.pow_le_pow' (show shiftBits n + 3 ≤ boxBits n - 1 by unfold shiftBits boxBits; omega)
  rw [pow_add] at h
  have := Nat.one_le_two_pow (n := shiftBits n)
  omega

theorem cover (n : ℕ) : KbCover (keyBox n) (2^shiftBits n) :=
  kbCover_of_eq _ (keyBox_def n) (by unfold boxBits; omega) _ (sub_add_le_of (box_room n))

theorem abort_product (n : ℕ) :
    Fintype.card (PIdxD (dims n)) * (dims n).N * (4*2^shiftBits n + 1) * 2^n ≤ 2^boxBits n := by
  have hp : Fintype.card (PIdxD (dims n)) ≤ Fintype.card (KCol (Wb (dims n)) (Jh (dims n)) (dims n).K (2^22)) := by
    simp only [PIdxD, PIdx, KCol, BCol, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    change 2^22 * _ + _ ≤ 2^22 * (_ + _) + _
    gcongr
    all_goals first | exact Nat.le_add_right _ _ | exact le_rfl
  have h4 : 4 * 2^shiftBits n + 1 ≤ 2^(shiftBits n + 3) := by
    have := Nat.one_le_two_pow (n := shiftBits n)
    rw [pow_add]; omega
  exact (Params.pow_mul_le' (Params.pow_mul_le' (Params.pow_mul_le' (hp.trans (col_count_le n))
    (degree_bits_le n) rfl) h4 rfl) (le_refl (2^n)) rfl).trans
    (Params.pow_le_pow' (by unfold boxBits shiftBits; omega))

noncomputable irreducible_def inner (n : ℕ) : Finset (PIdxD (dims n) → Rg (dims n)) := famBall (dims n).q (dims n).N (PIdxD (dims n))
  (2 ^ (boxBits n - 1) - 1 - 2 * 2^shiftBits n)

theorem abort (n : ℕ) (mpk : MPKt (dims n)) (F : BP Pos)
    (T : (ZIdx (dims n).K (2^(dims n).b) → Rg (dims n)) → PIdxD (dims n) → Rg (dims n))
    (ht : ∀ y p, cnorm (T (gadDec (S := setting (dims n)) y) p) ≤ 2^shiftBits n) :
    keyLaw (S := setting (dims n)) (keyBox n).Big (keyBox n).Small (keyBox n).hBig gadDec
      (helperMap (dims n)) mpk F T none ≤ ((2 : ℝ≥0∞)^n)⁻¹ := by
  have hB := (key_bounds n).1
  have h1 : 1 ≤ boxBits n := by unfold boxBits; omega
  have big : (keyBox n).Big = famBig (dims n).q (dims n).N (PIdxD (dims n)) (boxBits n) hB := by
    rw [keyBox_def]; exact kbOf_Big _ _ _ _
  have small : (keyBox n).Small = famBall (dims n).q (dims n).N (PIdxD (dims n)) (acceptRadius n) := by
    rw [keyBox_def]; rfl
  have hs : inner n ⊆ (keyBox n).Big :=
    @subset_of_eq (dims n).q (dims n).N _ (PIdxD (dims n)) _ _ (inner n) (keyBox n).Big _ (boxBits n) hB (inner_def n) big h1 (by exact Nat.sub_le _ _)
  have hr := box_room n
  have hin : ∀ z ∈ inner n, ∀ y, z - T (gadDec (S := setting (dims n)) y) ∈ (keyBox n).Small := by
    intro z hz y
    exact @sub_mem_of_eq (dims n).q (dims n).N _ (PIdxD (dims n)) _ _ (inner n) (keyBox n).Small (acceptRadius n) _ (2^shiftBits n) (inner_def n) small (by unfold acceptRadius; omega) _ (ht y) z hz
  refine (keyLaw_none_le (S := setting (dims n)) (keyBox n).Big (keyBox n).Small (keyBox n).hBig gadDec (helperMap (dims n)) mpk F T (inner n) hs hin).trans ?_
  have h4 : 4 * 2^shiftBits n + 1 ≤ 2^boxBits n := by
    have h := Params.pow_le_pow' (show shiftBits n+3 ≤ boxBits n by unfold shiftBits boxBits; omega)
    rw [pow_add] at h
    have := Nat.one_le_two_pow (n := shiftBits n)
    omega
  exact @abort_of_eq (dims n).q (dims n).N _ (PIdxD (dims n)) _ _ (inner n) (keyBox n).Big (boxBits n) (2^shiftBits n) n hB (inner_def n) big h1 h4 (abort_product n)

end AdvancedEncryption.ExpLUT.Asymptotic
