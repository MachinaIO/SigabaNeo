import SigabaNeoStd.Lattices.GPU.Trapdoor.Accumulator
import SigabaNeoStd.Lattices.GPU.Trapdoor.Reduction

/-!
# Integer inputs to the acceptance test

The first launch uses one or three reductions. Refinement uses the eleven
digit-plane reductions and the previous buffer. The same 192-bit coin is
used by every call. The buffer holds an unsigned integer once a complete
round has been accumulated. Signed intermediate additions may wrap.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Accumulator

open Matrix SigabaNeo.Lattices.Trapdoor.MP12
open scoped Matrix

set_option exponentiation.threshold 400

variable {m n b s : ℕ} {X : Integral m n} {p : ZV m} {v : ZV n}

def start (b : ℕ) (a d : ZV n) : ℤ :=
  let s := Decision.shift b
  let t := addTerm 0 (Reduction.sum fun i ↦ a i * a i) (208-s)
  if Lifting.components b = 1 then t else
    addTerm (addTerm t (Reduction.sum fun i ↦ 2 * a i * d i) (208-s+s))
      (Reduction.sum fun i ↦ d i * d i) (208-s+2*s)

theorem start_eq (hc : ∀ j, ∑ i, |X i j| ≤ 2^19) (hn : n ≤ 2^16)
    (hp : ∀ i, |p i| ≤ Lifting.proposal b) :
    start b (Lifting.first b X p) (Lifting.second b X p) =
      Lifting.total (Decision.shift b) (Lifting.first b X p) (Lifting.second b X p) % 2^352 := by
  have ha' := Lifting.first_range hc hp
  have hd' := Lifting.second_range hc hp
  have h0 (i) : |Lifting.first b X p i * Lifting.first b X p i| ≤ 2^100 := by
    rw [abs_mul]
    exact (mul_le_mul (ha' i) (ha' i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h1 (i) : |2 * Lifting.first b X p i * Lifting.second b X p i| ≤ 2^100 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (ha' i) (abs_nonneg _)) (hd' i) (abs_nonneg _)
      (by positivity)).trans (by norm_num)
  have h2 (i) : |Lifting.second b X p i * Lifting.second b X p i| ≤ 2^100 := by
    rw [abs_mul]
    exact (mul_le_mul (hd' i) (hd' i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  simp only [start, Reduction.sum_eq hn h0, Reduction.sum_eq hn h1, Reduction.sum_eq hn h2]
  by_cases h : n = 0
  · subst n
    simp only [Lifting.total, Finset.univ_eq_empty, Finset.sum_empty,
      addTerm_eq _ (by norm_num : |(0:ℤ)| < 2^127), zero_mul, add_zero, Int.zero_emod, ite_self]
  obtain ⟨ha, hd, he⟩ := (Lifting.ranges hc hp hn Finset.univ ⟨0, by omega⟩).2.2.2.2.2
  simp only [Lifting.total, addTerm_eq _ (ha.trans_lt (by norm_num : (2:ℤ)^116 < 2^127)),
    zero_add]
  split
  · rename_i h1
    simp only [Lifting.second_kept h1, mul_zero, Finset.sum_const_zero, zero_mul, add_zero]
  · rw [addTerm_eq _ (he.trans_lt (by norm_num)),
      addTerm_eq _ (hd.trans_lt (by norm_num)), Int.emod_add_emod,
      add_assoc, Int.emod_add_emod, ← add_assoc]

def dot (v : ZV n) (a : ℕ → ZV n) (j : ℕ) : ℤ :=
  Reduction.sum fun i ↦ v i * Recovery.centered (Recovery.residue (a j i) Recovery.q)

theorem dot_eq {a : ℕ → ZV n} (ha : Planes.Fits a) (hn : n ≤ 2^16)
    (hv : ∀ i, |v i| ≤ 2^74) (j : ℕ) : dot v a j = v ⬝ᵥ a j := by
  have hc (i : Fin n) : Recovery.centered (Recovery.residue (a j i) Recovery.q) = a j i := by
    have hq := congrArg Int.toNat (Planes.residues_eq ha j (by decide : 2^24 < Recovery.q)
      (by decide) i)
    simp only [Planes.residues, Int.toNat_natCast] at hq
    rw [hq, Recovery.centered_eq ((ha.plane j i).trans (by decide))]
  simp only [dot, hc, dotProduct]
  refine Reduction.sum_eq hn fun i ↦ ?_
  rw [abs_mul]
  exact (mul_le_mul (hv i) (ha.plane j i) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem dot_bound (hn : n ≤ 2^16) (hs : s ≤ 30) (hv : ∀ i, |v i| ≤ 2^(44+s))
    {a : ℕ → ZV n} (ha : Planes.Fits a) (j : ℕ) (T : Finset (Fin n)) :
    |∑ i ∈ T, v i * a j i| ≤ 2^114 := by
  refine (Lifting.sum_range hn (B := 2^74 * 2^24) (by positivity) (fun i ↦ ?_) T).trans_eq
    (by norm_num)
  rw [abs_mul]
  exact mul_le_mul ((hv i).trans (pow_le_pow_right₀ (by norm_num) (by omega))) (ha.plane j i)
    (abs_nonneg _) (by positivity)

/- The same accumulator consumes either the two-prime NTT products
or their specification as flattened integer matrix products. -/
def bufferWith (b : ℕ) (a d : ZV n) (product : (ℕ → ZV n) → Fin n → ℕ → ℤ) : ℕ → ℤ
  | 0 => start b a d
  | k+1 =>
    let v := fun i ↦ a i + d i * 2 ^ Decision.shift b
    let planes := Planes.stateWith product (Decision.shift b) v (k+1)
    addTerms (bufferWith b a d product k) (dot v planes) (24 * ·) 11

def buffer (b : ℕ) (X : Integral m n) (p : ZV m) :=
  bufferWith b (Lifting.first b X p) (Lifting.second b X p) (Planes.recovered X)

theorem buffer_zero :
    buffer b X p 0 = start b (Lifting.first b X p) (Lifting.second b X p) := rfl

theorem buffer_succ (k : ℕ) :
    buffer b X p (k+1) = addTerms (buffer b X p k)
      (dot (Lifting.value b X p) (Planes.state X (Decision.shift b) (Lifting.value b X p) (k+1)))
      (24 * ·) 11 := rfl

def exactSum (X : Integral m n) (s : ℕ) (v : ZV n) (k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), v ⬝ᵥ Planes.unpack (Planes.state X s v j)

theorem dot_sum {a : ℕ → ZV n} (ha : Planes.Fits a) (hn : n ≤ 2^16)
    (hv : ∀ i, |v i| ≤ 2^74) :
    ∑ j ∈ Finset.range 11, dot v a j * 2^(24*j) = v ⬝ᵥ Planes.unpack a := by
  simp only [dot_eq ha hn hv, dotProduct, Planes.unpack, Planes.planeSum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

theorem buffer_eq (hc : ∀ j, ∑ i, |X i j| ≤ 2^19) (hn : n ≤ 2^16)
    (hr : rowBound X ≤ 2^35) (hp : ∀ i, |p i| ≤ Lifting.proposal b)
    (hv : ∀ i, |(Xᵀ *ᵥ p) i| ≤ 2^(44+Decision.shift b)) (k : ℕ) :
    buffer b X p k = exactSum X (Decision.shift b) (Xᵀ *ᵥ p) k % 2^352 := by
  have hs := Decision.shift_le b
  induction k with
  | zero =>
    rw [buffer_zero, start_eq hc hn hp, Lifting.total_value hc hp, exactSum, Finset.sum_range_one,
      Planes.state_zero]
    congr 1
    rw [Finset.mul_sum, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Planes.unpack_initial hs hv]; ring
  | succ k ih =>
    have ha := Planes.fits_state hr hs hv (k+1)
    have hv' (i) : |(Xᵀ *ᵥ p) i| ≤ 2^74 := (hv i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hd (j : ℕ) (_ : j < 11) :
        |dot (Xᵀ *ᵥ p) (Planes.state X (Decision.shift b) (Xᵀ *ᵥ p) (k+1)) j| < 2^127 := by
      rw [dot_eq ha hn hv']
      exact (dot_bound hn hs hv ha j Finset.univ).trans_lt (by norm_num)
    rw [buffer_succ]
    rw [funext (Lifting.value_eq hc hp), addTerms_eq _ _ _ hd, ih, Int.emod_add_emod,
      dot_sum ha hn hv']
    rw [exactSum, exactSum, Finset.sum_range_succ (n := k+1)]

theorem exactSum_lt (hr : rowBound X ≤ 2^35) (hs : s ≤ 30) (hn : n ≤ 2^16)
    (hv : ∀ i, |v i| ≤ 2^(44+s)) {k : ℕ} (hk : k ≤ 224) :
    |exactSum X s v k| < 2^(320+s) := by
  have hj (j : ℕ) : |v ⬝ᵥ Planes.unpack (Planes.state X s v j)| ≤ 2^(312+s) := by
    have ha := Planes.fits_state hr hs hv j
    refine (Lifting.sum_range hn (B := 2^(44+s) * 2^252) (by positivity)
      (fun i ↦ ?_) Finset.univ).trans_eq ?_
    · rw [abs_mul]
      exact mul_le_mul (hv i) (ha.value i) (abs_nonneg _) (by positivity)
    · rw [← pow_add, ← pow_add, show 16 + (44+s+252) = 312+s by omega]
  refine (Finset.abs_sum_le_sum_abs _ (Finset.range (k+1))).trans_lt
    ((Finset.sum_le_sum (fun j _ ↦ hj j)).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, show 320+s = 8+(312+s) by omega,
    pow_add (2:ℤ) 8]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast (show k+1 < 2^8 by omega)) (by positivity)

theorem partial_eq (hr : rowBound X ≤ 2^35) (hs : s ≤ 30)
    (hv : ∀ i, |(Xᵀ *ᵥ p) i| ≤ 2^(44+s)) (k : ℕ) :
    Decision.partialSum (scaledGram (realM X)) (scaledImage (realM X) s (realV p)) k =
      (exactSum X s (Xᵀ *ᵥ p) k : ℝ) / 2^(208+s+80) := by
  rw [Decision.scaledImage_eq, Decision.partialSum, exactSum]
  simp only [dotProduct, Planes.iterate_eq hr hs hv, Pi.smul_apply, smul_eq_mul,
    realV, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add, pow_add]
  field_simp

/-- Read 256 bits starting at bit `64+s`. -/
def readWord (b : ℕ) (z : ℤ) := (z.toNat / 2^(64+Decision.shift b)) % 2^256

def read (b : ℕ) (X : Integral m n) (p : ZV m) (k : ℕ) :=
  readWord b (buffer b X p k)

theorem read_eq (hc : ∀ j, ∑ i, |X i j| ≤ 2^19) (hn : n ≤ 2^16)
    (hr : rowBound X ≤ 2^35) (hp : ∀ i, |p i| ≤ Lifting.proposal b)
    (hv : ∀ i, |(Xᵀ *ᵥ p) i| ≤ 2^(44+Decision.shift b))
    {k : ℕ} (hk : k ≤ 224)
    (h0 : 0 ≤ Decision.partialSum (scaledGram (realM X))
      (scaledImage (realM X) (Decision.shift b) (realV p)) k) :
    read b X p k = Decision.word (Decision.partialSum (scaledGram (realM X))
      (scaledImage (realM X) (Decision.shift b) (realV p)) k) := by
  have hs := Decision.shift_le b
  rw [partial_eq hr hs hv] at h0 ⊢
  rw [le_div_iff₀ (by positivity), zero_mul, Int.cast_nonneg_iff] at h0
  have ht := (le_abs_self _).trans_lt (exactSum_lt hr hs hn hv hk)
  have ht' := ht.trans_le (pow_le_pow_right₀ (by norm_num) (show 320 + Decision.shift b ≤ 352 by omega))
  rw [read, readWord, buffer_eq hc hn hr hp hv, Int.emod_eq_of_lt h0 ht', Lifting.word_scaled h0]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Int.toNat_lt h0]
  push_cast
  rwa [show 256+(64+Decision.shift b) = 320+Decision.shift b by omega]

noncomputable def compareBuffer (b bound : ℕ) (sums : ℕ → ℤ) (c : ComparisonCoin) : Bool :=
  let first := readWord b (sums 0)
  Decision.choose first (fun k ↦ Decision.endpoints first (readWord b (sums k)) bound k) c

noncomputable def accept (b : ℕ) (X : Integral m n) (p : ZV m) :=
  compareBuffer b (rowBound X) (buffer b X p)

open Profile in
/-- For every reached proposal and coin the eleven-word test agrees with
the correction test used in the statistical proof. This includes the
early rejection at 64 and every possible refinement of the same coin. -/
theorem accept_eq {w : ℕ} {a : Public w} {t : Secret w} (h : Generated b a t)
    {p : Generated.Coordinates w} (hp : ∀ i, |(p i : ℝ)| ≤ 8 * S b) (c : ComparisonCoin) :
    accept b (flatFin (rowX t)) p c =
      Decision.accept (flatFin (rowX t)) (Decision.shift b) p c := by
  let X := flatFin (rowX t)
  let s := Decision.shift b
  let v := scaledImage (realM X) s (realV p)
  have hn := coordinates_le h
  have hr := rowBound_le h
  have hs := Decision.shift_le b
  have he := @read_eq _ _ _ _ _ (Lifting.column_generated h) hn hr
    (Lifting.proposal_bound hp) (Lifting.image_bound h hp)
  have hz : Decision.partialSum (scaledGram (realM X)) v 0 = Decision.firstTerm v := by
    rw [Decision.partialSum, Decision.firstTerm, Finset.sum_range_one, floorIterates, sq_dot]
  have h0 : 0 ≤ Decision.firstTerm v := div_nonneg (sq_nonneg' _) (by positivity)
  have e0 : read b X p 0 = Decision.word (Decision.firstTerm v) := by
    rw [← hz]
    exact he (k := 0) (by decide) (hz.symm ▸ h0)
  change Decision.choose (read b X p 0)
    (fun k ↦ Decision.endpoints (read b X p 0) (read b X p k) (rowBound X) k) c =
      Decision.choose (Decision.word (Decision.firstTerm v)) (Decision.interval X s p) c
  rw [e0, Decision.choose, Decision.choose]
  split
  · rfl
  rename_i hsmall
  have hd : Decision.firstTerm v ≤ 64 := by
    rw [Decision.word, Nat.le_floor_iff (mul_nonneg h0 (by positivity))] at hsmall
    push_cast at hsmall
    linarith
  have hcon := scaledGram_contraction _ (rowBound_spec X) (Nat.cast_nonneg _) (by exact_mod_cast hr)
  refine Decision.rounds_congr c (fun k _ hk ↦ ?_)
  have hn0 := Decision.partial_nonneg hcon hn hd (Decision.nonzero_firstTerm X p hs) hk
  exact congrArg (fun l ↦ Decision.endpoints (Decision.word (Decision.firstTerm v)) l (rowBound X) k)
    (he hk hn0)

end SigabaNeo.Lattices.GPU.Trapdoor.Accumulator
