import PE.ExpLUT.Practical.Correctness.Extended

/-! Build the pre-decryption witness internally. The residual is bounded
separately on the ordinary and evaluated parts of the actual key layout.
The three numeric margins are decided by the Lean kernel. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

def evidence (K : PK p) (F : FinitePE.BP p) (C : CT p) (z : ℕ) (s : Big p) (E : CT p) :
    Evidence p where
  s := secretRow p (S p s)
  em := pol E.2.1
  error := rowError K F C s z
  maskRow := messageMask p s

theorem generated_rows (H : Fits p) (K : PK p) (F : FinitePE.BP p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (k : Key p) (hk : GeneratedKey.Sound K F k) :
    let C := encrypt K x b s E
    (audit K F k C (evidence K F C (F.result x) s E)).Encoded (F.result x) b := by
  let C := encrypt K x b s E
  refine ⟨hk.1, ?_, ?_⟩
  · intro j
    change pol (extended K F C j) - 0 =
      contract p (S p s) (fun i => (matrix K F).matrix i j) -
        (F.result x : RingOf p) * messageMask p s j + rowError K F C s (F.result x) j
    rw [rowError, rowDiff]
    abel
  · change pol (negacyclicMul (secret p s) ((toPublic K).messageRow 0) +
        (toPublic K).messageRow 1 + E.2.1 + Compact.mono 0 (payload p.q b)) -
        pol ((toPublic K).messageRow 1) =
      (∑ i, secretRow p (S p s) i * Negacyclic.ofCoeffs ((system (toPublic K)).target i)) +
        pol E.2.1 + algebraMap (ZMod p.q) (RingOf p) (payload p.q b)
    rw [system_target _ _ (W_pos H.alg)]
    simp only [secretRow, group_zero H.alg, aut_one, S, pol_add, pol_mul, pol_mono, pow_zero, mul_one]
    unfold pol
    ring

/-- Keep the evaluated block separate. Charging all key coordinates
at the full evaluation bound would lose the calendar margin. -/
def budget (p : Params) :=
  p.errorCutoff + (outputStart p * (p.n * prefixBound p * p.keyCutoff) +
    m p * (p.n * evalBound p * p.keyCutoff))

def Safe (p : Params) := budget p < (p.q+2)/4

theorem split_sum [NeZero p.q] (k : Key p) (e : Fin p.keyLength → RingOf p)
    (hk : ∀ j, cnorm (pol (k j)) ≤ p.keyCutoff)
    (hp : ∀ j, j.val < outputStart p → cnorm (e j) ≤ prefixBound p)
    (ht : ∀ j, outputStart p ≤ j.val → cnorm (e j) ≤ evalBound p) :
    cnorm (∑ j, e j * pol (k j)) ≤ outputStart p * (p.n * prefixBound p * p.keyCutoff) +
      m p * (p.n * evalBound p * p.keyCutoff) := by
  change cnorm (∑ j : Fin (outputStart p + m p), e j * pol (k j)) ≤ _
  rw [Fin.sum_univ_add]
  refine (cnorm_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (sum_bound (ι := Fin (outputStart p)) _ (B := p.n * prefixBound p * p.keyCutoff)
      (fun j => ?_)).trans_eq (by rw [Fintype.card_fin])
    exact (cnorm_mul_le _ _).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hp _ j.isLt)) (hk _))
  · refine (sum_bound (ι := Fin (m p)) _ (B := p.n * evalBound p * p.keyCutoff)
      (fun j => ?_)).trans_eq (by rw [Fintype.card_fin])
    exact (cnorm_mul_le _ _).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (ht _ (Nat.le_add_right _ j.val))) (hk _))

theorem phase_budget (H : Fits p) (K : PK p) (F : FinitePE.BP p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E)
    (k : Key p) (hk : GeneratedKey.Sound K F k) :
    let C := encrypt K x b s E
    cnorm (audit K F k C (evidence K F C (F.result x) s E)).residual ≤ budget p := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  exact (cnorm_sub_le _ _).trans (Nat.add_le_add he.message
    (split_sum k (rowError K F (encrypt K x b s E) s (F.result x))
      (fun j => (pol_bound _).mpr (hk.2 j)) (prefix_error H K x b s E hs he F _)
      (suffix_error H K x b s E hs he F)))

/-- Separate the layout computation so that the kernel never needs to
construct or sort the table of automorphism indices. -/
theorem margin_of_layout (p : Params) (a count : ℕ) (h : outputStart p = count)
    (hm : a * (p.errorCutoff + (count * (p.n * prefixBound p * p.keyCutoff) +
      m p * (p.n * evalBound p * p.keyCutoff))) < (p.q+2)/4) :
    a * budget p < (p.q+2)/4 := by
  rw [budget, h]
  exact hm

theorem small_margin : 98116 * budget small < (small.q+2)/4 := by
  refine margin_of_layout small 98116 1180 ?_ ?_
  · unfold outputStart Params.helperIndices
    rw [List.length_mergeSort, List.length_map]
    decide +kernel
  · decide +kernel

theorem noisy_margin : 23683 * budget smallNoisy < (smallNoisy.q+2)/4 := by
  refine margin_of_layout smallNoisy 23683 1180 ?_ ?_
  · unfold outputStart Params.helperIndices
    rw [List.length_mergeSort, List.length_map]
    decide +kernel
  · decide +kernel

theorem calendar_margin : 11 * budget calendar < (calendar.q+2)/4 := by
  refine margin_of_layout calendar 11 774656 ?_ ?_
  · unfold outputStart Params.helperIndices
    rw [List.length_mergeSort, List.length_map]
    decide +kernel
  · decide +kernel

theorem small_safe : Safe small :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 98116)).trans_lt small_margin

theorem noisy_safe : Safe smallNoisy :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 23683)).trans_lt noisy_margin

theorem calendar_safe : Safe calendar :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 11)).trans_lt calendar_margin

#print axioms generated_rows
#print axioms split_sum
#print axioms phase_budget
#print axioms small_safe
#print axioms noisy_safe
#print axioms calendar_safe
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
