import SigabaNeoStd.Lattices.GPU.Trapdoor.Recovery
import SigabaNeoStd.Lattices.GPU.Trapdoor.Interval
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Lifting a proposal and recovering its image

`lift_kernel` in `cuda/operations.cuh` writes a proposal coordinate `x` with `|x| ≤ 8 S`
as residues modulo `q` and `aux`. When `S*8 < aux` the coordinate is kept. Otherwise it
is split into `low = x mod 2^scale` and `high = x >> scale`. The matrix product
multiplies each stored vector by `Xᵀ` exactly modulo both primes, and `norm_v_kernel` in
`cuda/perturb.cuh` recovers the signed products `a`, `b`, stores `v = a + b*2^scale` and
accumulates `a*a`, `2*a*b` and `b*b`.

This file works with the canonical residue of each integer product. The proof in
`Transform/Images.lean` derives both residues from the CUDA butterflies, reversed
coefficient views and matrix accumulation.

* `split_eq`, `low_lt`, `high_range`, `high_residue`, `kept_residue`: the stored words.
* `low_image`, `high_image`, `kept_image`: the products fit the two-limb recovery.
* `value_eq`: the recovered `draw->v[i]` equals `(Xᵀ p) i`.
* `total_eq`, `firstTerm_total`, `word_total`: the three partial sums and their scaling.
* `ranges`: every signed intermediate value of `norm_v_kernel` fits 128 bits.
* `image_bound`, `value_generated`, `ranges_generated`: the case of a generated trapdoor.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Lifting

open SigabaNeo.Lattices.RingMatrix (flat)

open SigabaNeo.Lattices.Trapdoor.MP12 Matrix Cslib Recovery
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile

/-- `S*8` in `mp12.cuh`. -/
def proposal (b : ℕ) : ℕ := 2 ^ Geometric.gLog b * 2^18 * 8

/-- `components` in `mp12.cuh`. -/
def components (b : ℕ) : ℕ := if proposal b < aux then 1 else 2

/-- Conversion of a signed 64-bit integer to `int32_t`. -/
def word (x : ℤ) : ℤ := i32 (u32 x)

/-- `uint32_t(uint64_t(x) & ((1ULL << scale) - 1))`. -/
def low (b : ℕ) (x : ℤ) : ℕ := u32 (x % 2^64 % 2 ^ Decision.shift b)

/-- The arithmetic shift `x >> scale`. -/
def high (b : ℕ) (x : ℤ) : ℤ := x / 2 ^ Decision.shift b

/-! ## One coordinate -/

theorem word_eq {x : ℤ} (hl : -2^31 ≤ x) (hu : x < 2^31) : word x = x := by
  unfold word i32 u32
  omega

theorem scale_pos (b : ℕ) : (0 : ℤ) < 2 ^ Decision.shift b := by positivity

theorem scale_le (b : ℕ) : (2 : ℤ) ^ Decision.shift b ≤ 2^30 :=
  pow_le_pow_right₀ (by norm_num) (Decision.shift_le b)

theorem proposal_eq (b : ℕ) : (proposal b : ℤ) = 2 ^ (Geometric.gLog b + 21) := by
  unfold proposal
  push_cast
  ring

/-- The proposal bound is at most `2^25` units of the split. -/
theorem proposal_le (b : ℕ) : (proposal b : ℤ) ≤ 2^25 * 2 ^ Decision.shift b := by
  have h : Geometric.gLog b ≤ Decision.shift b + 4 := by
    unfold Decision.shift
    omega
  rw [proposal_eq, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The proposal bound fits 56 bits, so `uint64_t(x)` and `x >> scale` are exact. -/
theorem proposal_fits (b : ℕ) : (proposal b : ℤ) ≤ 2^55 := by
  rw [proposal_eq]
  exact pow_le_pow_right₀ (by norm_num) (by have := Geometric.gLog_le b; omega)

theorem proposal_lt {b : ℕ} (h : components b = 1) : proposal b < aux := by
  unfold components at h
  by_contra hn
  simp [hn] at h

/-- The mask keeps the canonical residue modulo `2^scale`, also for negative `x`. -/
theorem low_cast (b : ℕ) (x : ℤ) : (low b x : ℤ) = x % 2 ^ Decision.shift b := by
  have hd : (2 : ℤ) ^ Decision.shift b ∣ 2^64 :=
    pow_dvd_pow 2 ((Decision.shift_le b).trans (by norm_num))
  have h0 := Int.emod_nonneg x (scale_pos b).ne'
  have h1 := Int.emod_lt_of_pos x (scale_pos b)
  have h2 := scale_le b
  unfold low u32
  rw [Int.emod_emod_of_dvd x hd]
  generalize x % 2 ^ Decision.shift b = r at *
  generalize (2 : ℤ) ^ Decision.shift b = P at *
  omega

theorem low_lt (b : ℕ) (x : ℤ) : low b x < 2^30 := by
  have h : (low b x : ℤ) < 2^30 := by
    rw [low_cast]
    exact (Int.emod_lt_of_pos x (scale_pos b)).trans_le (scale_le b)
  exact_mod_cast h

/-- The low part is its own canonical residue modulo `q` and modulo `aux`. -/
theorem low_residue (b : ℕ) (x : ℤ) {p : ℕ} (hp : 2^30 ≤ p) :
    ((low b x : ℤ) % p).toNat = low b x := by
  have h := low_lt b x
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

/-- The two parts reassemble to the coordinate. -/
theorem split_eq (b : ℕ) (x : ℤ) : (low b x : ℤ) + high b x * 2 ^ Decision.shift b = x := by
  rw [low_cast, high, Int.emod_def]
  ring

theorem high_range {b : ℕ} {x : ℤ} (h : |x| ≤ proposal b) : |high b x| ≤ 2^25 := by
  have hp := proposal_le b
  have h0 := scale_pos b
  rw [abs_le] at h ⊢
  unfold high
  constructor
  · rw [Int.le_ediv_iff_mul_le h0]
    linarith
  · have hl : x / 2 ^ Decision.shift b < 2^25 + 1 := by
      rw [Int.ediv_lt_iff_lt_mul h0]
      linarith
    exact Int.lt_add_one_iff.mp hl

theorem high_word {b : ℕ} {x : ℤ} (h : |x| ≤ proposal b) : word (high b x) = high b x := by
  have hr := abs_le.mp (high_range h)
  exact word_eq (by omega) (by omega)

/-- The high part is stored as a canonical residue, also when it is negative. -/
theorem high_residue {b : ℕ} {x : ℤ} (h : |x| ≤ proposal b) {p : ℕ} (hl : 2^25 < p)
    (hp : p < 2^31) :
    (residue (word (high b x)) p : ℤ) = high b x % p ∧ residue (word (high b x)) p < p := by
  have hr := abs_le.mp (high_range h)
  rw [high_word h]
  exact ⟨residue_eq hp (by omega) (by omega), residue_lt hp (by omega) (by omega)⟩

theorem kept_word {b : ℕ} {x : ℤ} (hc : components b = 1) (h : |x| ≤ proposal b) :
    word x = x := by
  have hp := proposal_lt hc
  rw [abs_le] at h
  unfold aux at hp
  exact word_eq (by omega) (by omega)

/-- A kept coordinate is stored as a canonical residue, also when it is negative. -/
theorem kept_residue {b : ℕ} {x : ℤ} (hc : components b = 1) (h : |x| ≤ proposal b) {p : ℕ}
    (hl : aux ≤ p) (hp : p < 2^31) :
    (residue (word x) p : ℤ) = x % p ∧ residue (word x) p < p := by
  have ha := proposal_lt hc
  rw [kept_word hc h]
  rw [abs_le] at h
  exact ⟨residue_eq hp (by omega) (by omega), residue_lt hp (by omega) (by omega)⟩

/-! ## The stored vectors and their products -/

variable {m n : ℕ}

/-- The canonical residue of an exact product, as written by the matrix product. -/
def limb (k : ℕ) (y : ℤ) : ℕ := (y % k).toNat

/-- The first component written by `lift_kernel` for the modulus `k`. -/
def storedLow (b k : ℕ) (p : ZV m) : ZV m := fun r ↦
  if components b = 1 then residue (word (p r)) k else low b (p r)

/-- The second component written by `lift_kernel` for the modulus `k`. -/
def storedHigh (b k : ℕ) (p : ZV m) : ZV m := fun r ↦ residue (word (high b (p r))) k

def lowV (b : ℕ) (p : ZV m) : ZV m := fun r ↦ low b (p r)

def highV (b : ℕ) (p : ZV m) : ZV m := fun r ↦ high b (p r)

/-- An exact modular product depends only on the residues of its argument. -/
theorem product_emod (X : Integral m n) {u v : ZV m} {k : ℤ} (h : ∀ r, u r % k = v r % k)
    (i : Fin n) : (Xᵀ *ᵥ u) i % k = (Xᵀ *ᵥ v) i % k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Int.ModEq.sum fun r _ ↦ Int.ModEq.mul_left _ (h r)

/-- A column bound of `X` bounds every coordinate of `Xᵀ u`. -/
theorem transpose_bound (X : Integral m n) {c B : ℤ} (hc : ∀ j, ∑ r, |X r j| ≤ c)
    (hB : 0 ≤ B) {u : ZV m} (hu : ∀ r, |u r| ≤ B) (j : Fin n) : |(Xᵀ *ᵥ u) j| ≤ c * B := by
  calc |(Xᵀ *ᵥ u) j| = |∑ r, X r j * u r| := by
        simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ r, |X r j| * B :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hu r) (abs_nonneg _))
    _ ≤ c * B := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hc j) hB

/-- The two products reassemble to the image of the proposal. -/
theorem split_image (X : Integral m n) (b : ℕ) (p : ZV m) (i : Fin n) :
    (Xᵀ *ᵥ lowV b p) i + (Xᵀ *ᵥ highV b p) i * 2 ^ Decision.shift b = (Xᵀ *ᵥ p) i := by
  have e : lowV b p + (2 ^ Decision.shift b : ℤ) • highV b p = p := funext fun r ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lowV, highV]
    rw [mul_comm]
    exact split_eq b (p r)
  conv_rhs => rw [← e]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

section Bounds

variable {X : Integral m n} {b : ℕ} {p : ZV m}

theorem low_image (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (i : Fin n) :
    |(Xᵀ *ᵥ lowV b p) i| ≤ 2^49 := by
  refine (transpose_bound X hc (B := 2^30) (by norm_num) (fun r ↦ ?_) i).trans (by norm_num)
  have h := low_lt b (p r)
  rw [abs_le]
  unfold lowV
  omega

theorem high_image (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hp : ∀ r, |p r| ≤ proposal b)
    (i : Fin n) : |(Xᵀ *ᵥ highV b p) i| ≤ 2^44 :=
  (transpose_bound X hc (B := 2^25) (by norm_num) (fun r ↦ high_range (hp r)) i).trans
    (by norm_num)

theorem kept_image (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hp : ∀ r, |p r| ≤ proposal b)
    (hk : components b = 1) (i : Fin n) : |(Xᵀ *ᵥ p) i| ≤ 2^50 := by
  refine (transpose_bound X hc (B := 2^31) (by norm_num) (fun r ↦ ?_) i).trans (by norm_num)
  have h := proposal_lt hk
  unfold aux at h
  exact (hp r).trans (by omega)

/-- The image is bounded by the column bound times the proposal bound. -/
theorem image_le (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hp : ∀ r, |p r| ≤ proposal b) (i : Fin n) :
    |(Xᵀ *ᵥ p) i| ≤ 2^19 * proposal b :=
  transpose_bound X hc (by positivity) hp i

/-- The products of the stored residues have the residues of the exact products. -/
theorem stored_kept (hp : ∀ r, |p r| ≤ proposal b) (hk : components b = 1) {k : ℕ}
    (hl : aux ≤ k) (hu : k < 2^31) (i : Fin n) :
    limb k ((Xᵀ *ᵥ storedLow b k p) i) = limb k ((Xᵀ *ᵥ p) i) := by
  unfold limb
  rw [product_emod X (v := p) fun r ↦ ?_]
  unfold storedLow
  simp only [hk, ↓reduceIte]
  rw [(kept_residue hk (hp r) hl hu).1, Int.emod_emod_of_dvd _ dvd_rfl]

theorem stored_low (hk : components b ≠ 1) (k : ℕ) (i : Fin n) :
    limb k ((Xᵀ *ᵥ storedLow b k p) i) = limb k ((Xᵀ *ᵥ lowV b p) i) := by
  have e : storedLow b k p = lowV b p := funext fun r ↦ by
    unfold storedLow lowV
    simp only [hk, ↓reduceIte]
  rw [e]

theorem stored_high (hp : ∀ r, |p r| ≤ proposal b) {k : ℕ} (hl : 2^25 < k) (hu : k < 2^31)
    (i : Fin n) :
    limb k ((Xᵀ *ᵥ storedHigh b k p) i) = limb k ((Xᵀ *ᵥ highV b p) i) := by
  unfold limb
  rw [product_emod X (v := highV b p) fun r ↦ ?_]
  unfold storedHigh highV
  rw [(high_residue (hp r) hl hu).1, Int.emod_emod_of_dvd _ dvd_rfl]

end Bounds

/-! ## `norm_v_kernel` -/

/-- `a` in `norm_v_kernel`. -/
def first (b : ℕ) (X : Integral m n) (p : ZV m) (i : Fin n) : ℤ :=
  recover (limb q ((Xᵀ *ᵥ storedLow b q p) i)) (limb aux ((Xᵀ *ᵥ storedLow b aux p) i))

/-- `b` in `norm_v_kernel`. -/
def second (b : ℕ) (X : Integral m n) (p : ZV m) (i : Fin n) : ℤ :=
  if components b = 1 then 0
  else recover (limb q ((Xᵀ *ᵥ storedHigh b q p) i)) (limb aux ((Xᵀ *ᵥ storedHigh b aux p) i))

/-- `draw->v[i]` in `norm_v_kernel`. -/
def value (b : ℕ) (X : Integral m n) (p : ZV m) (i : Fin n) : ℤ :=
  first b X p i + second b X p i * 2 ^ Decision.shift b

section Recovered

variable {X : Integral m n} {b : ℕ} {p : ZV m}

theorem first_kept (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hp : ∀ r, |p r| ≤ proposal b)
    (hk : components b = 1) (i : Fin n) : first b X p i = (Xᵀ *ᵥ p) i := by
  unfold first
  rw [stored_kept hp hk (by decide) (by decide), stored_kept hp hk le_rfl (by decide)]
  exact recover_of_le ((kept_image hc hp hk i).trans (by norm_num))

theorem first_split (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hk : components b ≠ 1) (i : Fin n) :
    first b X p i = (Xᵀ *ᵥ lowV b p) i := by
  unfold first
  rw [stored_low hk, stored_low hk]
  exact recover_of_le ((low_image hc i).trans (by norm_num))

theorem second_kept (hk : components b = 1) (i : Fin n) : second b X p i = 0 := by
  simp only [second, hk, ↓reduceIte]

theorem second_split (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hp : ∀ r, |p r| ≤ proposal b)
    (hk : components b ≠ 1) (i : Fin n) : second b X p i = (Xᵀ *ᵥ highV b p) i := by
  unfold second
  simp only [hk, ↓reduceIte]
  rw [stored_high hp (by decide) (by decide), stored_high hp (by decide) (by decide)]
  exact recover_of_le ((high_image hc hp i).trans (by norm_num))

/-- `norm_v_kernel` stores the image of the proposal under `Xᵀ`. -/
theorem value_eq (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hp : ∀ r, |p r| ≤ proposal b) (i : Fin n) :
    value b X p i = (Xᵀ *ᵥ p) i := by
  unfold value
  by_cases hk : components b = 1
  · rw [first_kept hc hp hk, second_kept hk, zero_mul, add_zero]
  · rw [first_split hc hk, second_split hc hp hk, split_image]

theorem first_range (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hp : ∀ r, |p r| ≤ proposal b)
    (i : Fin n) : |first b X p i| ≤ 2^50 := by
  by_cases hk : components b = 1
  · rw [first_kept hc hp hk]
    exact kept_image hc hp hk i
  · rw [first_split hc hk]
    exact (low_image hc i).trans (by norm_num)

theorem second_range (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hp : ∀ r, |p r| ≤ proposal b)
    (i : Fin n) : |second b X p i| ≤ 2^44 := by
  by_cases hk : components b = 1
  · rw [second_kept hk]
    norm_num
  · rw [second_split hc hp hk]
    exact high_image hc hp i

theorem value_range (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hp : ∀ r, |p r| ≤ proposal b)
    (i : Fin n) : |value b X p i| ≤ 2^74 := by
  rw [value_eq hc hp]
  have h := proposal_fits b
  exact (image_le hc hp i).trans (by omega)

end Recovered

/-! ## The squared norm -/

/-- The sum accumulated by `decision_kernel<true>` from the partial sums of `a*a`,
`2*a*b` and `b*b`, with the shifts `208-scale+j*scale`. -/
def total (s : ℕ) (a b : ZV n) : ℤ :=
  (∑ i, a i * a i) * 2 ^ (208 - s) + (∑ i, 2 * a i * b i) * 2 ^ (208 - s + s) +
    (∑ i, b i * b i) * 2 ^ (208 - s + 2 * s)

/-- The three sums recover the squared norm of `a + b*2^s`. -/
theorem total_eq (s : ℕ) (a b : ZV n) :
    total s a b = 2 ^ (208 - s) * ∑ i, (a i + b i * 2^s) ^ 2 := by
  unfold total
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The accumulated sum is the squared norm of the image, scaled by `2^(208-scale)`. -/
theorem total_value {X : Integral m n} {b : ℕ} {p : ZV m} (hc : ∀ j, ∑ r, |X r j| ≤ 2^19)
    (hp : ∀ r, |p r| ≤ proposal b) :
    total (Decision.shift b) (first b X p) (second b X p) =
      2 ^ (208 - Decision.shift b) * ∑ i, ((Xᵀ *ᵥ p) i) ^ 2 := by
  rw [total_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← value_eq hc hp i, value]

theorem firstTerm_image (X : Integral m n) (p : ZV m) (s : ℕ) :
    Decision.firstTerm (scaledImage (realM X) s (realV p)) =
      ((∑ i, ((Xᵀ *ᵥ p) i) ^ 2 : ℤ) : ℝ) / 2 ^ (2 * s + 80) := by
  rw [Decision.scaledImage_eq, Decision.firstTerm, SigabaNeo.Lattices.Trapdoor.MP12.sq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, realV]
  push_cast
  rw [pow_add, mul_comm 2 s, pow_mul]
  field_simp

/-- The first term of the cost is the accumulated sum divided by `2^(208+scale+80)`. -/
theorem firstTerm_total {X : Integral m n} {b : ℕ} {p : ZV m}
    (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hp : ∀ r, |p r| ≤ proposal b) :
    Decision.firstTerm (scaledImage (realM X) (Decision.shift b) (realV p)) =
      (total (Decision.shift b) (first b X p) (second b X p) : ℝ) /
        2 ^ (208 + Decision.shift b + 80) := by
  have hs := Decision.shift_le b
  rw [firstTerm_image, total_value hc hp]
  have e : 208 + Decision.shift b + 80 = (208 - Decision.shift b) + (2 * Decision.shift b + 80) := by
    omega
  rw [e, pow_add]
  push_cast
  field_simp
  ring

theorem word_scaled {t : ℤ} (ht : 0 ≤ t) (s : ℕ) :
    Decision.word ((t : ℝ) / 2 ^ (208 + s + 80)) = t.toNat / 2 ^ (64 + s) := by
  obtain ⟨T, rfl⟩ := Int.eq_ofNat_of_zero_le ht
  rw [Int.toNat_natCast, Decision.word]
  have e : ((T : ℤ) : ℝ) / 2 ^ (208 + s + 80) * 2^224 =
      (T : ℝ) / ((2 ^ (64 + s) : ℕ) : ℝ) := by
    rw [show 208 + s + 80 = (64 + s) + 224 by omega, pow_add]
    push_cast
    field_simp
  rw [e, Nat.floor_div_eq_div]

/-- `decide` shifts the accumulated sum by `64+scale` bits, which gives the first term
with 224 fractional bits. -/
theorem word_total {X : Integral m n} {b : ℕ} {p : ZV m}
    (hc : ∀ j, ∑ r, |X r j| ≤ 2^19) (hp : ∀ r, |p r| ≤ proposal b) :
    Decision.word (Decision.firstTerm (scaledImage (realM X) (Decision.shift b) (realV p))) =
      (total (Decision.shift b) (first b X p) (second b X p)).toNat /
        2 ^ (64 + Decision.shift b) := by
  have h0 : 0 ≤ total (Decision.shift b) (first b X p) (second b X p) := by
    rw [total_value hc hp]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  rw [firstTerm_total hc hp, word_scaled h0]

/-! ## Intermediate ranges -/

theorem sum_range (hn : n ≤ 2^16) {f : Fin n → ℤ} {B : ℤ} (hB : 0 ≤ B) (hf : ∀ i, |f i| ≤ B)
    (T : Finset (Fin n)) : |∑ i ∈ T, f i| ≤ 2^16 * B := by
  have hT : (T.card : ℤ) ≤ 2^16 := by
    exact_mod_cast (Finset.card_le_univ T).trans (by simpa using hn)
  calc |∑ i ∈ T, f i| ≤ ∑ i ∈ T, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ T, B := Finset.sum_le_sum fun i _ ↦ hf i
    _ = T.card * B := by simp
    _ ≤ 2^16 * B := mul_le_mul_of_nonneg_right hT hB

/-- Every signed value of `norm_v_kernel` and every partial sum of its three products
over any set of coordinates is far inside the signed 128-bit range. -/
theorem ranges {X : Integral m n} {b : ℕ} {p : ZV m} (hc : ∀ j, ∑ r, |X r j| ≤ 2^19)
    (hp : ∀ r, |p r| ≤ proposal b) (hn : n ≤ 2^16) (T : Finset (Fin n)) (i : Fin n) :
    |first b X p i| ≤ 2^50 ∧ |second b X p i| ≤ 2^44 ∧
    |second b X p i * 2 ^ Decision.shift b| ≤ 2^74 ∧ |value b X p i| ≤ 2^74 ∧
    |2 * first b X p i| ≤ 2^51 ∧
    |∑ j ∈ T, first b X p j * first b X p j| ≤ 2^116 ∧
    |∑ j ∈ T, 2 * first b X p j * second b X p j| ≤ 2^111 ∧
    |∑ j ∈ T, second b X p j * second b X p j| ≤ 2^104 := by
  have ha := first_range hc hp
  have hb := second_range hc hp
  refine ⟨ha i, hb i, ?_, value_range hc hp i, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (scale_pos b)]
    exact (mul_le_mul (hb i) (scale_le b) (scale_pos b).le (by norm_num)).trans (by norm_num)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)).trans (by norm_num)
  · refine (sum_range hn (B := 2^100) (by norm_num) (fun j ↦ ?_) T).trans (by norm_num)
    rw [abs_mul]
    exact (mul_le_mul (ha j) (ha j) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · refine (sum_range hn (B := 2^95) (by norm_num) (fun j ↦ ?_) T).trans (by norm_num)
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (ha j) (abs_nonneg _)) (hb j) (abs_nonneg _)
      (by positivity)).trans (by norm_num)
  · refine (sum_range hn (B := 2^88) (by norm_num) (fun j ↦ ?_) T).trans (by norm_num)
    rw [abs_mul]
    exact (mul_le_mul (hb j) (hb j) (abs_nonneg _) (by norm_num)).trans (by norm_num)

set_option exponentiation.threshold 400 in
/-- The accumulated sum fits the eleven words of `Sum`. -/
theorem total_range {X : Integral m n} {b : ℕ} {p : ZV m} (hc : ∀ j, ∑ r, |X r j| ≤ 2^19)
    (hp : ∀ r, |p r| ≤ proposal b) (hn : n ≤ 2^16) :
    0 ≤ total (Decision.shift b) (first b X p) (second b X p) ∧
      total (Decision.shift b) (first b X p) (second b X p) < 2^351 := by
  rw [total_value hc hp]
  have h0 : 0 ≤ ∑ i, ((Xᵀ *ᵥ p) i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hv : ∑ i, ((Xᵀ *ᵥ p) i) ^ 2 ≤ 2^16 * (2^44 * 2 ^ Decision.shift b) ^ 2 := by
    refine (le_abs_self _).trans (sum_range hn (by positivity) (fun i ↦ ?_) Finset.univ)
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((image_le hc hp i).trans ?_) 2
    linarith [proposal_le b]
  have hP : (2 : ℤ) ^ (208 - Decision.shift b) * 2 ^ Decision.shift b = 2^208 := by
    rw [← pow_add]
    congr 1
    have := Decision.shift_le b
    omega
  refine ⟨mul_nonneg (by positivity) h0, ?_⟩
  calc 2 ^ (208 - Decision.shift b) * ∑ i, ((Xᵀ *ᵥ p) i) ^ 2
      ≤ 2 ^ (208 - Decision.shift b) * (2^16 * (2^44 * 2 ^ Decision.shift b) ^ 2) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 2^104 * (2 ^ (208 - Decision.shift b) * 2 ^ Decision.shift b) * 2 ^ Decision.shift b := by
        ring
    _ = 2^312 * 2 ^ Decision.shift b := by
        rw [hP]
        norm_num
    _ ≤ 2^312 * 2^30 := mul_le_mul_of_nonneg_left (scale_le b) (by positivity)
    _ < 2^351 := by norm_num

/-! ## A generated trapdoor -/

section General

variable {N k w η : ℕ}

/-- Every column of the coefficient matrix `(T; I)` has absolute sum at most `k N η + 1`. -/
theorem column_abs (t : Trap N k w) (ht : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ))
    (j : Fin w × Fin N) : ∑ r, |flat (rowX t) r j| ≤ (k : ℤ) * N * η + 1 := by
  have upper : ∀ (a : Fin k) (l : Fin N), |flat (rowX t) (.inl a,l) j| ≤ (η : ℤ) :=
    fun a l ↦ abs_rotMatrix_le (ht j.1 a) l j.2
  have lower : ∀ (a : Fin w) (l : Fin N), flat (rowX t) (.inr a,l) j =
      (1 : Matrix (Fin w × Fin N) (Fin w × Fin N) ℤ) (a,l) j := by
    intro a l
    rw [← flat_identity]
    rfl
  have one : ∑ r, |(1 : Matrix (Fin w × Fin N) (Fin w × Fin N) ℤ) r j| = 1 := by
    simp [Matrix.one_apply, apply_ite abs]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  apply add_le_add
  · refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun l _ ↦ upper a l).trans_eq ?_
    simp
    ring
  · simp_rw [lower]
    exact ((Fintype.sum_prod_type
      (fun r ↦ |(1 : Matrix (Fin w × Fin N) (Fin w × Fin N) ℤ) r j|)).symm.trans one).le

end General

variable {b w : ℕ} {a : Profile.Public w} {t : Profile.Secret w}

/-- The column bound of a generated key in the CUDA profile. -/
theorem column_generated (h : Profile.Generated b a t) (j : Fin (flatRows (Fin w) 1024)) :
    ∑ r, |flatFin (rowX t) r j| ≤ 2^19 := by
  have ht := (generated_row (η := 2) (b := b) h.generated.choose_spec).2
  simp only [flatFin, Matrix.submatrix_apply]
  rw [Equiv.sum_comp (Fintype.equivFin ((Fin 136 ⊕ Fin w) × Fin 1024)).symm
    (fun r ↦ |flat (rowX t) r ((Fintype.equivFin _).symm j)|)]
  exact (column_abs t ht _).trans (by norm_num)

/-- The integer form of the bound of `whiteLaw_bound`. -/
theorem proposal_bound {p : Profile.Generated.Coordinates w}
    (hp : ∀ i, |(p i : ℝ)| ≤ 8 * Profile.S b) (i) : |p i| ≤ proposal b := by
  have e : 8 * Profile.S b = ((proposal b : ℕ) : ℝ) := by
    simp only [Profile.S, Profile.G, proposal, Geometric.gLog]
    push_cast
    ring
  have h := hp i
  rw [e] at h
  exact_mod_cast h

/-- Every coordinate of the image of a proposal fits `44 + scale` bits. -/
theorem image_bound (h : Profile.Generated b a t) {p : Profile.Generated.Coordinates w}
    (hp : ∀ i, |(p i : ℝ)| ≤ 8 * Profile.S b) (i) :
    |((flatFin (rowX t))ᵀ *ᵥ p) i| ≤ 2 ^ (44 + Decision.shift b) := by
  have hg : 44 + Decision.shift b = 19 + (Geometric.gLog b + 21) := by
    have := Nat.clog_pos (by decide : 1 < 2) (lt_min h.base (by decide : 1 < 2013265921))
    unfold Decision.shift Geometric.gLog
    omega
  refine (image_le (column_generated h) (proposal_bound hp) i).trans_eq ?_
  rw [proposal_eq, hg, ← pow_add]

/-- `norm_v_kernel` stores the image of every proposal under the generated trapdoor. -/
theorem value_generated (h : Profile.Generated b a t) {p : Profile.Generated.Coordinates w}
    (hp : ∀ i, |(p i : ℝ)| ≤ 8 * Profile.S b) (i) :
    value b (flatFin (rowX t)) p i = ((flatFin (rowX t))ᵀ *ᵥ p) i :=
  value_eq (column_generated h) (proposal_bound hp) i

/-- The partial sums of `norm_v_kernel` give the first term of the correction cost. -/
theorem word_generated (h : Profile.Generated b a t) {p : Profile.Generated.Coordinates w}
    (hp : ∀ i, |(p i : ℝ)| ≤ 8 * Profile.S b) :
    Decision.word (Decision.firstTerm
        (scaledImage (realM (flatFin (rowX t))) (Decision.shift b) (realV p))) =
      (total (Decision.shift b) (first b (flatFin (rowX t)) p)
        (second b (flatFin (rowX t)) p)).toNat / 2 ^ (64 + Decision.shift b) :=
  word_total (column_generated h) (proposal_bound hp)

/-- The intermediate ranges of `norm_v_kernel` for a generated trapdoor. -/
theorem ranges_generated (h : Profile.Generated b a t) {p : Profile.Generated.Coordinates w}
    (hp : ∀ i, |(p i : ℝ)| ≤ 8 * Profile.S b) (T : Finset (Fin (flatRows (Fin w) 1024))) (i) :
    |first b (flatFin (rowX t)) p i| ≤ 2^50 ∧ |second b (flatFin (rowX t)) p i| ≤ 2^44 ∧
    |second b (flatFin (rowX t)) p i * 2 ^ Decision.shift b| ≤ 2^74 ∧
    |value b (flatFin (rowX t)) p i| ≤ 2^74 ∧ |2 * first b (flatFin (rowX t)) p i| ≤ 2^51 ∧
    |∑ j ∈ T, first b (flatFin (rowX t)) p j * first b (flatFin (rowX t)) p j| ≤ 2^116 ∧
    |∑ j ∈ T, 2 * first b (flatFin (rowX t)) p j * second b (flatFin (rowX t)) p j| ≤ 2^111 ∧
    |∑ j ∈ T, second b (flatFin (rowX t)) p j * second b (flatFin (rowX t)) p j| ≤ 2^104 :=
  ranges (column_generated h) (proposal_bound hp) (coordinates_le h) T i

end SigabaNeo.Lattices.GPU.Trapdoor.Lifting
