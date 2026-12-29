import PE.ExpLUT.RunBlockLayout

/-!
# Algebra of the negacyclic block transform

Old slots 15-25. All statements are about the definitions in `RunBlockPlan`.

* `orth_sum`, `orth_double`: orthogonality of the powers of a root `w` with
  `w ^ (2^l) = -1` in an arbitrary commutative ring, and the double-sum identity.
* `view_right`, `view_left`, `view_rotate`: cyclic rotations of a length `P` vector
  multiply its view by a power of `X`, resp. by `root p ^ k` and `root p ^ (T - k)`.
* `view_horner`, `view_trans`, `view_trans_fwd`, `view_trans_inv`: the transform is a
  weighted sum of views.
* `view_cyclic`: the view of a length `P` cyclic convolution is the product of views.
* `view_fold`, `view_coeffs`: the low-high fold, coefficient `i < M` is `diff p v i`.
* `view_result`: the composed block product identity used by the lifting step.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset Schoolbook

/-! ## Orthogonality in a general commutative ring -/

section Orth
variable {A : Type*} [CommRing A]

theorem blk_geom_halves (z : A) (B : ℕ) :
    ∑ k ∈ range (2 * B), z ^ k = (1 + z ^ B) * ∑ k ∈ range B, z ^ k := by
  rw [two_mul, sum_range_add, add_mul, one_mul, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by rw [pow_add]

theorem blk_orth_step (l : ℕ)
    (hQ : ∀ (w : A) (r : ℕ), w ^ (2 ^ l) = -1 →
      ∑ k ∈ range (2 ^ l), (w ^ (r + r)) ^ k = if 2 ^ l ∣ r then ((2 ^ l : ℕ) : A) else 0)
    (w : A) (t : ℕ) (hw : w ^ (2 ^ l) = -1) :
    ∑ k ∈ range (2 ^ (l + 1)), (w ^ t) ^ k =
      if 2 ^ (l + 1) ∣ t then ((2 ^ (l + 1) : ℕ) : A) else 0 := by
  rw [pow_succ', blk_geom_halves]
  have hz : (w ^ t) ^ (2 ^ l) = (-1) ^ t := by rw [← pow_mul, mul_comm, pow_mul, hw]
  rw [hz]
  rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h2 : (-1 : A) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; simp
    rw [h2, hQ w r hw]
    have hd : 2 * 2 ^ l ∣ r + r ↔ 2 ^ l ∣ r := by
      rw [← two_mul]; exact Nat.mul_dvd_mul_iff_left (by norm_num)
    by_cases h : 2 ^ l ∣ r
    · rw [ite_eq_left h, ite_eq_left (hd.2 h)]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hd.1 h'))]; ring
  · have h2 : (-1 : A) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    rw [h2, add_neg_cancel, zero_mul, ite_eq_right]
    intro h'
    have := dvd_trans (dvd_mul_right 2 (2 ^ l)) h'
    omega

/-- Orthogonality: for `w ^ (2^l) = -1` and `T = 2^(l+1)`, the powers of `w ^ t` sum to `T`
if `T ∣ t` and to zero otherwise. -/
theorem orth_sum (l : ℕ) : ∀ (w : A) (t : ℕ), w ^ (2 ^ l) = -1 →
    ∑ k ∈ range (2 ^ (l + 1)), (w ^ t) ^ k =
      if 2 ^ (l + 1) ∣ t then ((2 ^ (l + 1) : ℕ) : A) else 0 := by
  induction l with
  | zero => exact blk_orth_step 0 (fun w r _ => by simp)
  | succ n ih =>
    refine blk_orth_step (n + 1) (fun w r hw => ?_)
    have hw2 : (w ^ 2) ^ (2 ^ n) = -1 := by rw [← pow_mul, ← pow_succ']; exact hw
    rw [← two_mul, pow_mul]
    exact ih (w ^ 2) r hw2

theorem blk_dvd_iff {T i j s : ℕ} (hij : i + j < T) (hs : s < T) :
    T ∣ (T - i) + (T - j) + s ↔ i + j = s := by
  constructor
  · intro h
    rcases le_or_gt (i + j) s with h1 | h1
    · have e : (T - i) + (T - j) + s = T * 2 + (s - (i + j)) := by omega
      rw [e, Nat.dvd_add_right (dvd_mul_right T 2)] at h
      have := Nat.eq_zero_of_dvd_of_lt h (by omega)
      omega
    · have e : (T - i) + (T - j) + s = T * 1 + (T + s - (i + j)) := by omega
      rw [e, Nat.dvd_add_right (dvd_mul_right T 1)] at h
      have := Nat.eq_zero_of_dvd_of_lt h (by omega)
      omega
  · intro h
    have e : (T - i) + (T - j) + s = T * 2 := by omega
    rw [e]
    exact dvd_mul_right T 2

/-- The forward/inverse double sum: with `w ^ B = -1`, `B = 2^l`, `T = 2B` and `s < T`,
the frequency products recombine to `T` times the block products of matching degree. -/
theorem orth_double {l B T : ℕ} (hB : B = 2 ^ l) (hT : T = 2 * B) {w : A}
    (hw : w ^ B = -1) (x y : ℕ → A) {s : ℕ} (hs : s < T) :
    ∑ k ∈ range T, (∑ i ∈ range B, x i * w ^ ((T - i) * k)) *
        (∑ j ∈ range B, y j * w ^ ((T - j) * k)) * w ^ (k * s) =
      ∑ i ∈ range B, ∑ j ∈ range B, if i + j = s then (T : A) * x i * y j else 0 := by
  subst hB
  have hT' : T = 2 ^ (l + 1) := by rw [hT, pow_succ']
  calc _ = ∑ k ∈ range T, ∑ i ∈ range (2 ^ l), ∑ j ∈ range (2 ^ l),
        x i * y j * (w ^ ((T - i) + (T - j) + s)) ^ k := by
          refine sum_congr rfl fun k _ => ?_
          rw [sum_mul_sum, sum_mul]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun j _ => ?_
          rw [← pow_mul, show ((T - i) + (T - j) + s) * k = (T - i) * k + (T - j) * k + k * s by
            ring, pow_add, pow_add]
          ring
    _ = ∑ i ∈ range (2 ^ l), ∑ j ∈ range (2 ^ l),
        x i * y j * ∑ k ∈ range T, (w ^ ((T - i) + (T - j) + s)) ^ k := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]
    _ = _ := by
          refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
          have hi' := mem_range.1 hi
          have hj' := mem_range.1 hj
          rw [hT', orth_sum l w _ hw, ← hT']
          have hd := blk_dvd_iff (T := T) (i := i) (j := j) (by omega) hs
          by_cases h : i + j = s
          · rw [ite_eq_left (hd.2 h), ite_eq_left h]; ring
          · rw [ite_eq_right (fun h' => h (hd.1 h')), ite_eq_right h]; ring

end Orth

/-! ## Views of rotations -/

section Views
variable {R : Type*} [CommRing R] (p : Plan)

theorem blk_monoX_P : (monoX p.M : Negacyclic R p.M) ^ p.P = 1 := by
  rw [Plan.P]; exact monoX_pow_two_n

theorem root_pow_B : (root p : Negacyclic R p.M) ^ p.B = -1 := by
  rw [root, ← pow_mul, p.shift_M]; exact monoX_pow_n

theorem root_pow_T : (root p : Negacyclic R p.M) ^ p.T = 1 := by
  rw [Plan.T, mul_comm, pow_mul, root_pow_B]; simp

theorem blk_sum_shift {A : Type*} [AddCommGroup A] (F : ℕ → A) (P : ℕ)
    (hF : ∀ i, F (i + P) = F i) (a : ℕ) :
    ∑ i ∈ range P, F (i + a) = ∑ i ∈ range P, F i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← ih]
    have h1 : ∑ i ∈ range (P + 1), F (i + a) = ∑ i ∈ range P, F (i + a) + F (P + a) :=
      sum_range_succ _ _
    have h2 : ∑ i ∈ range (P + 1), F (i + a) = ∑ i ∈ range P, F (i + 1 + a) + F (0 + a) :=
      sum_range_succ' _ _
    have h3 : F (P + a) = F (0 + a) := by rw [zero_add, add_comm, hF]
    have h4 : ∑ i ∈ range P, F (i + (a + 1)) = ∑ i ∈ range P, F (i + 1 + a) :=
      sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 a]
    rw [h4]
    have := h1.symm.trans h2
    rw [h3] at this
    exact (add_right_cancel this).symm

/-- A right rotation by `a ≤ P` multiplies the view by `X ^ a`. -/
theorem view_right (x : Vec R) {a : ℕ} (ha : a ≤ p.P) :
    view p (right p.P a x) = (monoX p.M : Negacyclic R p.M) ^ a * view p x := by
  have hXP := blk_monoX_P (R := R) p
  set X := (monoX p.M : Negacyclic R p.M)
  let G : ℕ → Negacyclic R p.M := fun j => x (j % p.P) • X ^ j
  have hG : ∀ j, G (j + p.P) = G j := by
    intro j; simp only [G, Nat.add_mod_right, pow_add, hXP, mul_one]
  unfold view embed
  calc ∑ i ∈ range p.P, right p.P a x i • X ^ i
        = ∑ i ∈ range p.P, X ^ a * G (i + (p.P - a)) := by
          refine sum_congr rfl fun i hi => ?_
          have hi' := mem_range.1 hi
          simp only [G]
          rw [mul_smul_comm, ← pow_add, show a + (i + (p.P - a)) = i + p.P by omega, pow_add,
            hXP, mul_one]
          congr 1
          unfold right
          split_ifs with h
          · rw [Nat.mod_eq_of_lt (by omega)]; congr 1; omega
          · rw [show i + (p.P - a) = (i - a) + p.P by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
    _ = X ^ a * ∑ i ∈ range p.P, G (i + (p.P - a)) := (mul_sum _ _ _).symm
    _ = X ^ a * ∑ i ∈ range p.P, G i := by rw [blk_sum_shift G p.P hG]
    _ = X ^ a * ∑ i ∈ range p.P, x i • X ^ i := by
          congr 1
          refine sum_congr rfl fun i hi => ?_
          simp only [G, Nat.mod_eq_of_lt (mem_range.1 hi)]

/-- A left rotation by `a ≤ P` multiplies the view by `X ^ (P - a)`. -/
theorem view_left (x : Vec R) {a : ℕ} (ha : a ≤ p.P) :
    view p (left p.P a x) = (monoX p.M : Negacyclic R p.M) ^ (p.P - a) * view p x := by
  have hXP := blk_monoX_P (R := R) p
  set X := (monoX p.M : Negacyclic R p.M)
  let G : ℕ → Negacyclic R p.M := fun j => x (j % p.P) • X ^ j
  have hG : ∀ j, G (j + p.P) = G j := by
    intro j; simp only [G, Nat.add_mod_right, pow_add, hXP, mul_one]
  unfold view embed
  calc ∑ i ∈ range p.P, left p.P a x i • X ^ i
        = ∑ i ∈ range p.P, X ^ (p.P - a) * G (i + a) := by
          refine sum_congr rfl fun i hi => ?_
          have hi' := mem_range.1 hi
          simp only [G]
          rw [mul_smul_comm, ← pow_add, show p.P - a + (i + a) = i + p.P by omega, pow_add,
            hXP, mul_one]
          congr 1
          unfold left
          split_ifs with h
          · rw [Nat.mod_eq_of_lt h]
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    _ = X ^ (p.P - a) * ∑ i ∈ range p.P, G (i + a) := (mul_sum _ _ _).symm
    _ = X ^ (p.P - a) * ∑ i ∈ range p.P, G i := by rw [blk_sum_shift G p.P hG]
    _ = X ^ (p.P - a) * ∑ i ∈ range p.P, x i • X ^ i := by
          congr 1
          refine sum_congr rfl fun i hi => ?_
          simp only [G, Nat.mod_eq_of_lt (mem_range.1 hi)]

theorem blk_shift_le {k : ℕ} (hk : k ≤ p.T) : k * p.step ≤ p.P := by
  rw [← p.shift_P, mul_comm p.step]; exact Nat.mul_le_mul_right _ hk

/-- Right rotation by `k * step` multiplies the view by `root p ^ k`. -/
theorem view_rotate_fwd (x : Vec R) {k : ℕ} (hk : k ≤ p.T) :
    view p (rotate p false k x) = root p ^ k * view p x := by
  simp only [rotate, Bool.false_eq_true, ite_false]
  rw [view_right p x (blk_shift_le p hk), root, ← pow_mul, mul_comm p.step]

/-- Left rotation by `k * step` multiplies the view by `root p ^ (T - k)`. -/
theorem view_rotate_inv (x : Vec R) {k : ℕ} (hk : k ≤ p.T) :
    view p (rotate p true k x) = root p ^ (p.T - k) * view p x := by
  simp only [rotate, ite_true]
  rw [view_left p x (blk_shift_le p hk), root, ← pow_mul, Nat.mul_sub, p.shift_P,
    mul_comm p.step]

/-- The twiddle applied by one Horner rotation. -/
def tw (inv : Bool) (k : ℕ) : Negacyclic R p.M :=
  if inv then root p ^ (p.T - k) else root p ^ k

theorem view_rotate (inv : Bool) (x : Vec R) {k : ℕ} (hk : k ≤ p.T) :
    view p (rotate p inv k x) = tw p inv k * view p x := by
  cases inv
  · rw [view_rotate_fwd p x hk]; rfl
  · rw [view_rotate_inv p x hk]; rfl

theorem view_add (x y : Vec R) : view p (fun i => x i + y i) = view p x + view p y := by
  simp only [view, embed, add_smul, sum_add_distrib]

theorem view_zero : view p (fun _ => (0 : R)) = 0 := by
  simp [view, embed]

/-- Horner accumulation as a weighted sum of views. -/
theorem view_horner (inv : Bool) (x : ℕ → Vec R) {k : ℕ} (hk : k ≤ p.T) (j : ℕ) :
    view p (horner p inv x k j) = ∑ i ∈ range j, tw p inv k ^ (j - i) * view p (x i) := by
  induction j with
  | zero => simp only [horner, view_zero, range_zero, sum_empty]
  | succ j ih =>
    simp only [horner]
    rw [view_rotate p inv _ hk, view_add, ih, sum_range_succ, mul_add, mul_sum,
      show j + 1 - j = 1 by omega, pow_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [← mul_assoc, ← pow_succ', show j + 1 - i = j - i + 1 by omega]

/-- The transform as a weighted sum of views, for arbitrary input slots. -/
theorem view_trans (inv : Bool) (x : ℕ → Vec R) {k : ℕ} (hk : k ≤ p.T) :
    view p (trans p inv x k) = ∑ i ∈ range p.T, tw p inv k ^ (p.T - i) * view p (x i) :=
  view_horner p inv x hk p.T

theorem view_trans_fwd (x : ℕ → Vec R) {k : ℕ} (hk : k ≤ p.T) :
    view p (trans p false x k) = ∑ i ∈ range p.T, view p (x i) * root p ^ ((p.T - i) * k) := by
  rw [view_trans p false x hk]
  refine sum_congr rfl fun i _ => ?_
  simp only [tw, Bool.false_eq_true, ite_false]
  rw [← pow_mul, mul_comm k, mul_comm]

theorem blk_root_exp (s k : ℕ) (hs : s ≤ p.T) (hk : k ≤ p.T) :
    (root p : Negacyclic R p.M) ^ ((p.T - s) * (p.T - k)) = root p ^ (k * s) := by
  have e : (p.T - s) * (p.T - k) + p.T * (s + k) = p.T * p.T + k * s := by
    zify [hs, hk]; ring
  calc (root p : Negacyclic R p.M) ^ ((p.T - s) * (p.T - k))
        = root p ^ ((p.T - s) * (p.T - k)) * (root p ^ p.T) ^ (s + k) := by
          rw [root_pow_T, one_pow, mul_one]
    _ = root p ^ ((p.T - s) * (p.T - k) + p.T * (s + k)) := by rw [← pow_mul, ← pow_add]
    _ = root p ^ (p.T * p.T + k * s) := by rw [e]
    _ = root p ^ (k * s) := by rw [pow_add, pow_mul, root_pow_T, one_pow, one_mul]

theorem view_trans_inv (x : ℕ → Vec R) {s : ℕ} (hs : s ≤ p.T) :
    view p (trans p true x s) = ∑ k ∈ range p.T, root p ^ (k * s) * view p (x k) := by
  rw [view_trans p true x hs]
  refine sum_congr rfl fun k hk => ?_
  simp only [tw, ite_true]
  rw [← pow_mul, blk_root_exp p s k hs (mem_range.1 hk).le]

/-! ## Views of cyclic products and the low-high fold -/

/-- A length `P` cyclic convolution is the product of views in the auxiliary ring. -/
theorem view_cyclic (x y : Vec R) : view p (cyclic p x y) = view p x * view p y := by
  have hXP := blk_monoX_P (R := R) p
  set X := (monoX p.M : Negacyclic R p.M)
  simp only [view, embed, cyclic]
  have h1 : ∑ k ∈ range p.P, (raw p x y k + raw p x y (p.P + k)) • X ^ k =
      ∑ k ∈ range (p.P + p.P), raw p x y k • X ^ k := by
    rw [sum_range_add, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [add_smul, pow_add, hXP, one_mul]
  rw [h1, sum_mul_sum]
  simp only [raw, sum_smul, ite_smul, zero_smul]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hi' := mem_range.1 hi
  have hj' := mem_range.1 hj
  rw [sum_ite_eq, ite_eq_left (mem_range.2 (by omega)), smul_mul_smul_comm, pow_add]

/-- The low-high fold: the view of a length `P = 2M` vector is the embedding of `diff`. -/
theorem view_fold (v : Vec R) : view p v = embed p.M p.M (diff p v) := by
  simp only [view, embed, diff, Plan.P]
  rw [two_mul, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add, monoX_pow_n, sub_smul, neg_one_mul, smul_neg, sub_eq_add_neg]

theorem view_coeffs (v : Vec R) {i : ℕ} (hi : i < p.M) :
    (view p v).coeffs ⟨i, hi⟩ = diff p v i := by
  rw [view_fold, embed, Negacyclic.coeffs_sum, Finset.sum_apply, sum_eq_single i]
  · rw [Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_monoX_pow_of_lt hi]; simp
  · intro j hj hne
    rw [Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_monoX_pow_of_lt (mem_range.1 hj)]
    simp [Ne.symm hne]
  · intro h; exact absurd (mem_range.2 hi) h

/-! ## The composed block product -/

theorem chunk_high (x : Vec R) {i : ℕ} (hi : p.B ≤ i) : chunk p x i = fun _ => 0 := by
  funext t; simp [chunk, show ¬ i < p.B by omega]

theorem view_trans_chunk (x : Vec R) {k : ℕ} (hk : k ≤ p.T) :
    view p (trans p false (chunk p x) k) =
      ∑ i ∈ range p.B, view p (chunk p x i) * root p ^ ((p.T - i) * k) := by
  rw [view_trans_fwd p _ hk]
  symm
  refine sum_subset (range_mono (by unfold Plan.T; omega)) fun i _ hi => ?_
  rw [chunk_high p x (by simpa using hi), view_zero, zero_mul]

/-- The view of the inverse transform of the pointwise products: `T` times the sum of block
products of matching index `i + j = s`. This is the hypothesis of the lifting step. -/
theorem view_result (x y : Vec R) {s : ℕ} (hs : s < p.T) :
    view p (result p x y s) =
      ∑ i ∈ range p.B, ∑ j ∈ range p.B,
        if i + j = s then (p.T : Negacyclic R p.M) * view p (chunk p x i) * view p (chunk p y j)
        else 0 := by
  unfold result
  rw [view_trans_inv p _ hs.le]
  have hB : p.B = 2 ^ p.l := rfl
  rw [← orth_double (T := p.T) hB rfl (root_pow_B p) (fun i => view p (chunk p x i))
    (fun j => view p (chunk p y j)) hs]
  refine sum_congr rfl fun k hk => ?_
  have hk' := (mem_range.1 hk).le
  simp only [freq]
  rw [view_cyclic, view_trans_chunk p x hk', view_trans_chunk p y hk']
  ring

end Views

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
