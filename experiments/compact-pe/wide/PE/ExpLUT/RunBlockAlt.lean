import PE.ExpLUT.RunBlockLayout

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset

variable {R : Type*} [CommRing R]

theorem altX_two (n : ℕ) : (monoX n : Negacyclic R n) ^ (2 * n) = 1 := by
  rw [two_mul, pow_add, monoX_pow_n]; norm_num

theorem altEmbed_add (n w : ℕ) (f g : Vec R) :
    embed n w (fun i => f i + g i) = embed n w f + embed n w g := by
  simp only [embed, add_smul, sum_add_distrib]

theorem altEmbed_zero (n w : ℕ) : embed n w (fun _ => (0 : R)) = 0 := by
  simp [embed]

theorem altRight (n w a : ℕ) (hw : (monoX n : Negacyclic R n) ^ w = 1) (ha : a ≤ w)
    (x : Vec R) : embed n w (right w a x) = (monoX n) ^ a * embed n w x := by
  obtain ⟨c, rfl⟩ : ∃ c, w = a + c := ⟨w - a, by omega⟩
  unfold embed right
  have e1 : ∑ i ∈ range (a + c), x (if i < a then i + (a + c) - a else i - a) •
        (monoX n : Negacyclic R n) ^ i
      = ∑ i ∈ range a, x (c + i) • (monoX n : Negacyclic R n) ^ i +
        ∑ i ∈ range c, x i • (monoX n : Negacyclic R n) ^ (a + i) := by
    rw [sum_range_add]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [if_pos hi]
      congr 2
      omega
    · refine sum_congr rfl fun i _ => ?_
      rw [if_neg (by omega)]
      congr 2
      omega
  have e2 : ∑ i ∈ range (a + c), x i • (monoX n : Negacyclic R n) ^ i
      = ∑ i ∈ range c, x i • (monoX n : Negacyclic R n) ^ i +
        ∑ i ∈ range a, x (c + i) • (monoX n : Negacyclic R n) ^ (c + i) := by
    rw [add_comm a c, sum_range_add]
  rw [e1, e2, mul_add, mul_sum, mul_sum, add_comm]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← pow_add]
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← pow_add, ← add_assoc, pow_add, hw, one_mul]

theorem altLeft_eq (w a : ℕ) (ha : a ≤ w) (x : Vec R) : left w a x = right w (w - a) x := by
  funext i
  unfold left right
  congr 1
  split_ifs <;> omega

/-- The multiplier of one rotation. -/
def altRho (p : Plan) (inv : Bool) (k : ℕ) : Negacyclic R p.M :=
  if inv then root p ^ (p.T - k) else root p ^ k

variable (p : Plan)

theorem altX_P : (monoX p.M : Negacyclic R p.M) ^ p.P = 1 := by
  rw [Plan.P]; exact altX_two _

theorem altRotate (inv : Bool) {k : ℕ} (hk : k ≤ p.T) (x : Vec R) :
    view p (rotate p inv k x) = altRho p inv k * view p x := by
  have hle : k * p.step ≤ p.P := by
    rw [← p.shift_P, mul_comm]; exact Nat.mul_le_mul_left _ hk
  cases inv
  · simp only [rotate, view, altRho, Bool.false_eq_true, if_false]
    rw [altRight _ _ _ (altX_P p) hle, root, ← pow_mul, mul_comm k]
  · simp only [rotate, view, altRho, if_true]
    rw [altLeft_eq _ _ hle, altRight _ _ _ (altX_P p) (Nat.sub_le _ _), root, ← pow_mul]
    congr 2
    rw [← p.shift_P]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hk
    rw [hc, Nat.add_sub_cancel_left, mul_add, mul_comm k, Nat.add_sub_cancel_left]

theorem altHorner (inv : Bool) (x : ℕ → Vec R) {k : ℕ} (hk : k ≤ p.T) (j : ℕ) :
    view p (horner p inv x k j) =
      ∑ i ∈ range j, altRho p inv k ^ (j - i) * view p (x i) := by
  induction j with
  | zero => simp [horner, view, embed]
  | succ j ih =>
    rw [horner, altRotate p inv hk, view, altEmbed_add, ← view, ← view, ih,
      sum_range_succ, mul_add, mul_sum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [← mul_assoc, ← pow_succ', show j + 1 - i = (j - i) + 1 by omega]
    · rw [Nat.add_sub_cancel_left, pow_one]

theorem altTrans (inv : Bool) (x : ℕ → Vec R) {k : ℕ} (hk : k ≤ p.T) :
    view p (trans p inv x k) =
      ∑ i ∈ range p.T, altRho p inv k ^ (p.T - i) * view p (x i) :=
  altHorner p inv x hk p.T

/-- One product term of a length `2P` convolution lands at one exponent mod `P`. -/
theorem altWrap {A : Type*} [CommRing A] (X : A) (P a : ℕ) (hX : X ^ P = 1) (ha : a < 2 * P)
    (c : R) [Module R A] :
    (∑ k ∈ range P, if a = k then c • X ^ k else 0) +
      (∑ k ∈ range P, if a = P + k then c • X ^ k else 0) = c • X ^ a := by
  rw [sum_ite_eq]
  by_cases h : a < P
  · rw [if_pos (mem_range.mpr h), sum_eq_zero (fun k _ => if_neg (by omega)), add_zero]
  · rw [if_neg (by simpa using h), zero_add,
      sum_eq_single (a - P) (fun k _ hk => if_neg (by omega))
        (fun hn => absurd (mem_range.mpr (by omega)) hn),
      if_pos (by omega)]
    congr 1
    rw [show a = P + (a - P) by omega, pow_add, hX, one_mul, Nat.add_sub_cancel_left]

theorem altCyclic (x y : Vec R) : view p (cyclic p x y) = view p x * view p y := by
  have hP := altX_P (R := R) p
  calc view p (cyclic p x y)
      = (∑ k ∈ range p.P, ∑ i ∈ range p.P, ∑ j ∈ range p.P,
          ((if i + j = k then (x i * y j) • (monoX p.M : Negacyclic R p.M) ^ k else 0) +
           (if i + j = p.P + k then (x i * y j) • (monoX p.M : Negacyclic R p.M) ^ k else 0))
            : Negacyclic R p.M) := by
        rw [view, embed]
        refine sum_congr rfl fun k _ => ?_
        simp only [cyclic, raw, add_smul, sum_smul, ite_smul, zero_smul, sum_add_distrib]
    _ = ∑ i ∈ range p.P, ∑ j ∈ range p.P, (x i * y j) • (monoX p.M : Negacyclic R p.M) ^ (i + j) := by
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [sum_add_distrib]
        exact altWrap _ _ _ hP (by simp only [mem_range] at hi hj; omega) _
    _ = view p x * view p y := by
        rw [view, view, embed, embed, sum_mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [smul_mul_smul_comm, pow_add]

/-! ## Orthogonality of the powers of a root with `w ^ (2^l) = -1` -/

theorem altOrthoAux {A : Type*} [CommRing A] (l : ℕ) :
    ∀ (w : A) (e : ℕ), w ^ (2 ^ l) = -1 → ¬ 2 ^ (l + 1) ∣ e →
      ∑ k ∈ range (2 ^ (l + 1)), w ^ (k * e) = 0 := by
  induction l with
  | zero =>
    intro w e hw he
    rw [pow_zero, pow_one] at hw
    subst hw
    have ho : Odd e := Nat.odd_iff.mpr (by simp at he; omega)
    simp [sum_range_succ, ho.neg_one_pow]
  | succ l ih =>
    intro w e hw he
    rw [show 2 ^ (l + 1 + 1) = 2 ^ (l + 1) + 2 ^ (l + 1) by ring, sum_range_add]
    have hs : ∀ k, w ^ ((2 ^ (l + 1) + k) * e) = (w ^ (2 ^ (l + 1))) ^ e * w ^ (k * e) := by
      intro k; rw [add_mul, pow_add, pow_mul]
    simp_rw [hs, hw, ← mul_sum]
    rcases Nat.even_or_odd e with ⟨f, hf⟩ | ho
    · subst hf
      have h2 := ih (w ^ 2) f (by rw [← pow_mul, ← pow_succ']; exact hw) (by
        intro h; apply he
        rw [pow_succ]
        rw [show f + f = f * 2 by ring]
        exact Nat.mul_dvd_mul_right h 2)
      have h3 : ∑ k ∈ range (2 ^ (l + 1)), w ^ (k * (f + f)) = 0 := by
        rw [← h2]
        refine sum_congr rfl fun k _ => ?_
        rw [← pow_mul]; ring_nf
      rw [h3]; ring
    · rw [ho.neg_one_pow]; ring

theorem altRoot_B : (root p : Negacyclic R p.M) ^ p.B = -1 := by
  rw [root, ← pow_mul, p.shift_M, monoX_pow_n]

theorem altRoot_T : (root p : Negacyclic R p.M) ^ p.T = 1 := by
  rw [Plan.T, mul_comm, pow_mul, altRoot_B]; norm_num

theorem altOrtho (e : ℕ) :
    ∑ k ∈ range p.T, (root p : Negacyclic R p.M) ^ (k * e) =
      if p.T ∣ e then (p.T : Negacyclic R p.M) else 0 := by
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have : ∀ k, (root p : Negacyclic R p.M) ^ (k * (p.T * c)) = 1 := by
      intro k
      rw [show k * (p.T * c) = p.T * (k * c) by ring, pow_mul, altRoot_T, one_pow]
    simp [this]
  · have hT := p.T_eq
    rw [hT] at h ⊢
    exact altOrthoAux p.l _ e (by rw [← Plan.B]; exact altRoot_B p) h


/-! ## The inverse transform of the pointwise products -/

theorem altPowEq {a b c d : ℕ} (h : a + p.T * c = b + p.T * d) :
    (root p : Negacyclic R p.M) ^ a = root p ^ b := by
  have e := congrArg (fun n => (root p : Negacyclic R p.M) ^ n) h
  simp only [pow_add, pow_mul, altRoot_T, one_pow, mul_one] at e
  exact e

theorem altDvd {i j s : ℕ} (hi : i < p.B) (hj : j < p.B) (hs : s < p.T) :
    p.T ∣ s + 2 * p.T - i - j ↔ i + j = s := by
  have hT : p.T = 2 * p.B := rfl
  constructor
  · rintro ⟨c, hc⟩
    have h1 : p.T * 1 < p.T * c := by rw [← hc]; omega
    have h2 : p.T * c < p.T * 3 := by rw [← hc]; omega
    have c1 := Nat.lt_of_mul_lt_mul_left h1
    have c2 := Nat.lt_of_mul_lt_mul_left h2
    have : c = 2 := by omega
    subst this
    omega
  · intro h
    exact ⟨2, by omega⟩

theorem altChunk_zero (x : Vec R) {i : ℕ} (hi : p.B ≤ i) : view p (chunk p x i) = 0 := by
  have : chunk p x i = fun _ => 0 := funext fun t => by
    rw [chunk, if_neg (by omega)]
  rw [this, view, altEmbed_zero]

theorem altResult (x y : Vec R) {s : ℕ} (hs : s < p.T) :
    view p (result p x y s) = ∑ i ∈ range p.B, ∑ j ∈ range p.B,
      if i + j = s then (p.T : Negacyclic R p.M) * view p (chunk p x i) * view p (chunk p y j)
      else 0 := by
  have hBT : p.B ≤ p.T := by rw [Plan.T]; omega
  have step1 : view p (result p x y s) = ∑ k ∈ range p.T, ∑ i ∈ range p.T, ∑ j ∈ range p.T,
      (root p : Negacyclic R p.M) ^ (k * (s + 2 * p.T - i - j)) *
        (view p (chunk p x i) * view p (chunk p y j)) := by
    rw [result, altTrans p true _ hs.le]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [freq, altCyclic, altTrans p false _ hk.le, altTrans p false _ hk.le, sum_mul_sum,
      mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hi hj
    simp only [altRho, ite_true, Bool.false_eq_true, ite_false]
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    have he : (root p : Negacyclic R p.M) ^ ((p.T - s) * (p.T - k)) * root p ^ (k * (p.T - i)) *
        root p ^ (k * (p.T - j)) = root p ^ (k * (s + 2 * p.T - i - j)) := by
      rw [← pow_add, ← pow_add]
      apply altPowEq p (c := s + k) (d := p.T)
      have h1 : i ≤ s + 2 * p.T := by omega
      have h2 : j ≤ s + 2 * p.T - i := by omega
      zify [hs.le, hk.le, hi.le, hj.le, h1, h2]
      ring
    rw [← he]
    ring
  have step2 : view p (result p x y s) = ∑ i ∈ range p.T, ∑ j ∈ range p.T,
      (if p.T ∣ s + 2 * p.T - i - j then (p.T : Negacyclic R p.M) else 0) *
        (view p (chunk p x i) * view p (chunk p y j)) := by
    rw [step1, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, altOrtho]
  rw [step2]
  symm
  calc _ = ∑ i ∈ range p.B, ∑ j ∈ range p.T,
        (if p.T ∣ s + 2 * p.T - i - j then (p.T : Negacyclic R p.M) else 0) *
          (view p (chunk p x i) * view p (chunk p y j)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [← sum_subset (s₁ := range p.B) (s₂ := range p.T)
          (fun a ha => by simp only [mem_range] at ha ⊢; omega) ?_]
        · refine sum_congr rfl fun j hj => ?_
          rw [mem_range] at hj
          by_cases h : i + j = s
          · rw [if_pos h, if_pos ((altDvd p hi hj hs).mpr h), mul_assoc]
          · rw [if_neg h, if_neg (fun h' => h ((altDvd p hi hj hs).mp h')), zero_mul]
        · intro j _ hj
          rw [mem_range] at hj
          rw [altChunk_zero p y (by omega), mul_zero, mul_zero]
    _ = _ := by
        apply sum_subset (fun a ha => by simp only [mem_range] at ha ⊢; omega)
        intro i _ hi
        rw [mem_range] at hi
        refine sum_eq_zero fun j _ => ?_
        rw [altChunk_zero p x (by omega), zero_mul, mul_zero]


/-! ## Lifting the block products to the full ring -/

theorem altFold3 (n : ℕ) (w : Vec R) : embed n n (fold3 n w) = embed n (3 * n) w := by
  have hX : (monoX n : Negacyclic R n) ^ n = -1 := monoX_pow_n
  rw [show 3 * n = n + n + n by ring, embed, embed, sum_range_add, sum_range_add]
  simp only [fold3, add_smul, sub_smul, sum_add_distrib, sum_sub_distrib]
  have e1 : ∀ k, w (n + k) • (monoX n : Negacyclic R n) ^ (n + k) =
      -(w (n + k) • (monoX n : Negacyclic R n) ^ k) := by
    intro k; rw [pow_add, hX, neg_one_mul, smul_neg]
  have e2 : ∀ k, w (n + n + k) • (monoX n : Negacyclic R n) ^ (n + n + k) =
      w (2 * n + k) • (monoX n : Negacyclic R n) ^ k := by
    intro k; rw [pow_add, pow_add, hX, two_mul]; simp
  simp only [e1, e2, sum_neg_distrib]
  abel

theorem altCoeff (n w : ℕ) (f : Vec R) (hw : w ≤ 2 * n) (t : Fin n) :
    (embed n w f).coeffs t =
      (if (t : ℕ) < w then f t else 0) - (if n + (t : ℕ) < w then f (n + t) else 0) := by
  rw [embed, Negacyclic.coeffs_sum, Finset.sum_apply]
  simp only [LutMath.coeffs_smul_monoX_pow, LutMath.ind]
  have ht := t.isLt
  have h : ∀ i ∈ range w, f i * ((if i % (2 * n) = (t : ℕ) then 1 else 0) -
      (if i % (2 * n) = (t : ℕ) + n then 1 else 0)) =
      (if i = (t : ℕ) then f i else 0) - (if i = n + (t : ℕ) then f i else 0) := by
    intro i hi
    rw [mem_range] at hi
    rw [Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : i = (t : ℕ)
    · subst h1
      rw [if_pos rfl, if_neg (by omega), if_pos rfl, if_neg (by omega)]; ring
    · by_cases h2 : i = n + (t : ℕ)
      · subst h2
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos rfl]; ring
      · rw [if_neg h1, if_neg (by omega), if_neg h1, if_neg h2]; ring
  rw [sum_congr rfl h, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_range]

theorem altSumBlocks {A : Type*} [AddCommMonoid A] (B m : ℕ) (f : ℕ → A) :
    ∑ u ∈ range (B * m), f u = ∑ i ∈ range B, ∑ a ∈ range m, f (i * m + a) := by
  induction B with
  | zero => simp
  | succ B ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem altEmbed_restrict (n w w' : ℕ) (f : Vec R) (h : w' ≤ w) (hf : ∀ i, w' ≤ i → f i = 0) :
    embed n w f = embed n w' f := by
  unfold embed
  symm
  apply sum_subset (fun a ha => by simp only [mem_range] at ha ⊢; omega)
  intro i hi hi'
  simp only [mem_range] at hi hi'
  rw [hf i (by omega), zero_smul]

theorem altView_chunk (x : Vec R) {i : ℕ} (hi : i < p.B) :
    view p (chunk p x i) =
      ∑ a ∈ range p.m, x (i * p.m + a) • (monoX p.M : Negacyclic R p.M) ^ a := by
  have hmP : p.m ≤ p.P := by unfold Plan.P Plan.M; omega
  rw [view, altEmbed_restrict _ _ _ _ hmP (fun t ht => by rw [chunk, if_neg (by omega)]), embed]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [chunk, if_pos ⟨hi, ha⟩]

theorem altTerm (n c : ℕ) (r q : R) (u w : ℕ) :
    (c : Negacyclic R n) * ((r • (monoX n : Negacyclic R n) ^ u) * (q • monoX n ^ w)) =
      ((c : R) * (r * q)) • (monoX n : Negacyclic R n) ^ (u + w) := by
  rw [smul_mul_smul_comm, ← pow_add, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R, smul_smul]

theorem altComm4 {A : Type*} [AddCommMonoid A] (s0 s1 s2 s3 s4 : Finset ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → A) :
    ∑ t ∈ s0, ∑ i ∈ s1, ∑ j ∈ s2, ∑ a ∈ s3, ∑ b ∈ s4, F t i j a b =
      ∑ i ∈ s1, ∑ j ∈ s2, ∑ a ∈ s3, ∑ b ∈ s4, ∑ t ∈ s0, F t i j a b := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

theorem altCollapse {A : Type*} [AddCommMonoid A] {S T : Finset ℕ} {u v : ℕ} (hu : u ∈ S)
    (hv : v ∈ T) (h : ℕ → ℕ → A) :
    ∑ s ∈ S, ∑ t ∈ T, (if u = s ∧ v = t then h s t else 0) = h u v := by
  rw [sum_eq_single_of_mem u hu (fun s _ hs => sum_eq_zero fun t _ => if_neg (fun e => hs e.1.symm)),
    sum_eq_single_of_mem v hv (fun t _ ht => if_neg (fun e => ht e.2.symm)), if_pos ⟨rfl, rfl⟩]

/-- The coefficients of one block product sum, without any wrap. -/
def altG (p : Plan) (x y : Vec R) (s t : ℕ) : R :=
  ∑ i ∈ range p.B, ∑ j ∈ range p.B, ∑ a ∈ range p.m, ∑ b ∈ range p.m,
    if i + j = s ∧ a + b = t then (p.T : R) * (x (i * p.m + a) * y (j * p.m + b)) else 0

theorem altBlockSum (x y : Vec R) (s : ℕ) :
    (∑ i ∈ range p.B, ∑ j ∈ range p.B,
      if i + j = s then (p.T : Negacyclic R p.M) * view p (chunk p x i) * view p (chunk p y j)
      else 0) = embed p.M p.M (altG p x y s) := by
  have hM : ∀ a b, a < p.m → b < p.m → a + b < p.M := by
    intro a b ha hb; unfold Plan.M; omega
  symm
  rw [embed]
  simp only [altG, sum_smul, ite_smul, zero_smul]
  rw [altComm4]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  by_cases h : i + j = s
  · rw [if_pos h, mul_assoc, altView_chunk p x hi, altView_chunk p y hj, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at ha hb
    simp only [h, true_and]
    rw [sum_ite_eq, if_pos (mem_range.mpr (hM a b ha hb)), altTerm]
  · rw [if_neg h]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun t _ => ?_
    simp [h]

theorem altLift {N : ℕ} (hN : N = p.B * p.m) (x y : Vec R) (v : ℕ → Vec R)
    (hv : ∀ s < p.T, view p (v s) = ∑ i ∈ range p.B, ∑ j ∈ range p.B,
      if i + j = s then (p.T : Negacyclic R p.M) * view p (chunk p x i) * view p (chunk p y j)
      else 0) :
    embed N N (fold3 N (spread p v)) = (p.T : Negacyclic R N) * embed N N x * embed N N y := by
  have hB := p.B_pos
  have hm := p.m_pos
  have hT : p.T = 2 * p.B := rfl
  have hMm : p.M = 2 * p.m := rfl
  have hPM : p.P = 2 * p.M := rfl
  -- the coefficients of each block result
  have hd : ∀ s < p.T, ∀ t (ht : t < p.M), diff p (v s) t = altG p x y s t := by
    intro s hs t ht
    have e := congrArg (fun z : Negacyclic R p.M => z.coeffs ⟨t, ht⟩)
      ((hv s hs).trans (altBlockSum p x y s))
    simp only [view] at e
    rw [altCoeff _ _ _ (by omega), altCoeff _ _ _ (by omega)] at e
    simp only [show t < p.P by omega, show p.M + t < p.P by omega, ite_true, ht,
      show ¬ p.M + t < p.M by omega, ite_false, sub_zero] at e
    exact e
  have hbound : ∀ s < p.T, ∀ t < p.M, s * p.m + t < 3 * N := by
    intro s hs t ht
    have h1 := Nat.mul_le_mul_right p.m (show s + 1 ≤ 2 * p.B by omega)
    rw [add_mul, one_mul, mul_assoc] at h1
    have h2 : p.m ≤ p.B * p.m := Nat.le_mul_of_pos_left _ hB
    omega
  have stepC : embed N N (fold3 N (spread p v)) = ∑ s ∈ range p.T, ∑ t ∈ range p.M,
      altG p x y s t • (monoX N : Negacyclic R N) ^ (s * p.m + t) := by
    rw [altFold3, embed]
    simp only [spread, sum_smul, ite_smul, zero_smul]
    rw [sum_comm]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at hs ht
    rw [sum_ite_eq, if_pos (mem_range.mpr (hbound s hs t ht)), hd s hs t ht]
  have stepD : (∑ s ∈ range p.T, ∑ t ∈ range p.M,
      altG p x y s t • (monoX N : Negacyclic R N) ^ (s * p.m + t)) =
      ∑ i ∈ range p.B, ∑ j ∈ range p.B, ∑ a ∈ range p.m, ∑ b ∈ range p.m,
        ((p.T : R) * (x (i * p.m + a) * y (j * p.m + b))) •
          (monoX N : Negacyclic R N) ^ ((i * p.m + a) + (j * p.m + b)) := by
    simp only [altG, sum_smul, ite_smul, zero_smul]
    rw [sum_congr rfl fun s _ => altComm4 _ _ _ _ _ _, altComm4]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun a ha =>
      sum_congr rfl fun b hb => ?_
    rw [mem_range] at hi hj ha hb
    rw [altCollapse (mem_range.mpr (by omega : i + j < p.T)) (mem_range.mpr (by omega : a + b < p.M))]
    congr 2
    ring
  have stepE : (p.T : Negacyclic R N) * embed N N x * embed N N y =
      ∑ i ∈ range p.B, ∑ j ∈ range p.B, ∑ a ∈ range p.m, ∑ b ∈ range p.m,
        ((p.T : R) * (x (i * p.m + a) * y (j * p.m + b))) •
          (monoX N : Negacyclic R N) ^ ((i * p.m + a) + (j * p.m + b)) := by
    rw [embed, embed, hN, altSumBlocks, altSumBlocks, mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [altTerm]
  rw [stepC, stepD, stepE]

/-- **The whole block route.** Two forward transforms, the pointwise cyclic products, the
inverse transform, the scatter and the three-way fold give `T` times the negacyclic product. -/
theorem altRoute {N : ℕ} (hN : N = p.B * p.m) (x y : Vec R) :
    embed N N (fold3 N (spread p (result p x y))) =
      (p.T : Negacyclic R N) * embed N N x * embed N N y :=
  altLift p hN x y _ fun _ hs => altResult p x y hs


/-! ## Coefficient bounds of the forward transform -/

theorem altRotate_at (inv : Bool) (k : ℕ) (f : Vec R) (i : ℕ) :
    ∃ i', rotate p inv k f i = f i' := by
  unfold rotate left right
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem altHorner_bound {q : ℕ} (inv : Bool) (x : ℕ → Vec (ZMod q)) {c : ℕ}
    (hx : ∀ j i, zabs (x j i) ≤ c) (k : ℕ) : ∀ j i, zabs (horner p inv x k j i) ≤ c * j := by
  intro j
  induction j with
  | zero => intro i; simp [horner, zabs_zero]
  | succ j ih =>
    intro i
    obtain ⟨i', hi'⟩ := altRotate_at p inv k (fun i => horner p inv x k j i + x j i) i
    rw [horner, hi']
    exact (zabs_add_le _ _).trans (by rw [Nat.mul_succ]; exact Nat.add_le_add (ih i') (hx j i'))

theorem altChunk_bound {q : ℕ} (x : Vec (ZMod q)) {c : ℕ}
    (hx : ∀ i < p.B * p.m, zabs (x i) ≤ c) (j t : ℕ) : zabs (chunk p x j t) ≤ c := by
  unfold chunk
  split
  · rename_i h
    apply hx
    have := Nat.mul_le_mul_right p.m (show j + 1 ≤ p.B by omega)
    rw [Nat.succ_mul] at this
    omega
  · rw [zabs_zero]; exact Nat.zero_le _

/-- Each transformed coefficient of a short input is a sum of `T` short values. -/
theorem altTrans_bound {q : ℕ} (x : Vec (ZMod q)) {c : ℕ}
    (hx : ∀ i < p.B * p.m, zabs (x i) ≤ c) (inv : Bool) (k i : ℕ) :
    zabs (trans p inv (chunk p x) k i) ≤ c * p.T :=
  altHorner_bound p inv _ (altChunk_bound p x hx) k p.T i

/-! ## The plan of the compact dimensions and the normalisation -/

/-- `l = ⌈log₂ (κ+1)⌉`, `d = 2^(b+1+⌈log₂ (l+1)⌉)`. -/
def altPlan (S κ : ℕ) : Plan where
  l := Nat.clog 2 (κ + 1)
  d := 2 ^ (Dim.addr S + 1 + Nat.clog 2 (Nat.clog 2 (κ + 1) + 1))
  hd := by positivity

theorem altPlan_size (S κ : ℕ) : (Dim.dims S κ).N = (altPlan S κ).B * (altPlan S κ).m := by
  show 2 ^ Dim.ringExp S κ = _
  simp only [Dim.ringExp, Plan.m, Plan.B, altPlan, ← pow_add]
  congr 1
  ring

theorem altPow_clog (κ : ℕ) : 2 ^ Nat.clog 2 (κ + 1) ≤ 2 * (κ + 1) := by
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · simp
  · have h := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (x := κ + 1) (by omega)
    have hc : 0 < Nat.clog 2 (κ + 1) := Nat.clog_pos (by decide) (by omega)
    rw [← Nat.succ_pred_eq_of_pos hc, pow_succ]
    omega

theorem altK_ge (S κ : ℕ) : 256 * (κ + 1) * 8 ≤ (Dim.dims S κ).K := by
  show _ ≤ Dim.modBits S κ
  simp only [Dim.modBits, Dim.volume, Dim.unit, Dim.logUnit]
  have h1 : 16 * (κ + 1) ≤ (Dim.addr S + 16) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 16 ≤ Dim.addr S + 16 + 4 * Nat.clog 2 (κ + 1) := by omega
  have h3 := Nat.mul_le_mul h1 h2
  nlinarith

theorem altPlan_short (S κ : ℕ) : 16 * (altPlan S κ).T ≤ (Dim.dims S κ).K := by
  rw [Plan.T_eq, pow_succ]
  have := altPow_clog κ
  have := altK_ge S κ
  simp only [altPlan]
  omega

theorem altPlan_reserve (S κ : ℕ) : 64 * (Dim.dims S κ).N ≤ limit (Dim.dims S κ) := by
  unfold limit
  have := altK_ge S κ
  have : 32 ≤ (Dim.dims S κ).K := by omega
  have := Nat.mul_le_mul_right (Dim.dims S κ).N this
  linarith

theorem altTwo_pow_K (D : Dims) : (2 : ZMod D.q) ^ D.K = 1 := by
  have h : (2 : ZMod D.q) ^ D.K = ((D.q + 1 : ℕ) : ZMod D.q) := by
    have : 1 ≤ 2 ^ D.K := Nat.one_le_two_pow
    rw [show D.q + 1 = 2 ^ D.K by simp only [Dim.Dims.q]; omega]
    push_cast; rfl
  rw [h]
  push_cast
  rw [ZMod.natCast_self, zero_add]

/-- `l+1` halvings undo the factor `T`. No primality is needed. -/
theorem altNormalize (D : Dims) : ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) * (p.T : ZMod D.q) = 1 := by
  rw [p.T_eq]
  push_cast
  rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel D.K_pos, altTwo_pow_K, one_pow]

theorem altEmbed_mul_left (n w : ℕ) (c : R) (f : Vec R) :
    embed n w (fun i => c * f i) = c • embed n w f := by
  simp only [embed, smul_sum, smul_smul]

/-- **The normalised route computes the ring product.** -/
theorem altRoute_ring (D : Dims) (hN : D.N = p.B * p.m) (x y : Rg D) :
    embed D.N D.N (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) *
      fold3 D.N (spread p (result p (Schoolbook.coeff x) (Schoolbook.coeff y))) i) = x * y := by
  rw [altEmbed_mul_left, altRoute p hN]
  have ex : embed D.N D.N (Schoolbook.coeff x) = x := (Schoolbook.expand x).symm
  have ey : embed D.N D.N (Schoolbook.coeff y) = y := (Schoolbook.expand y).symm
  rw [ex, ey, mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod D.q), smul_smul,
    altNormalize, one_smul]

/-- The coefficientwise form, as stored by `normalize` at `52 N`. -/
theorem altRoute_coeff (D : Dims) (hN : D.N = p.B * p.m) (x y : Rg D) {k : ℕ} (hk : k < D.N) :
    ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) *
      fold3 D.N (spread p (result p (Schoolbook.coeff x) (Schoolbook.coeff y))) k =
      Schoolbook.coeff (x * y) k := by
  have e := congrArg (fun z : Rg D => z.coeffs ⟨k, hk⟩) (altRoute_ring p D hN x y)
  rw [altCoeff _ _ _ (by omega), if_pos hk, if_neg (by omega), sub_zero] at e
  rw [e, Schoolbook.coeff, dif_pos hk]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks


noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset

variable {D : Dims} {κ : ℕ} {u : Units} {e : Env} {p : Plan}

/-! ## Execution of the scalar nodes -/

/-- Zeros on `[a, a+j)`, unchanged elsewhere. -/
def altWiped (f : Mem D) (a j : ℕ) : Mem D := fun i => if a ≤ i ∧ i < a + j then 0 else f i

theorem altIx (b : ℕ) (ts : List (String × Size)) (env : Env) :
    (ix b ts).eval κ env = b * env "N" + (ts.map fun x => Size.eval κ env x.2 * env x.1).sum := by
  simp [ix, Index.eval, Size.eval]

theorem altWipe {b : ℕ} {sz : Size} {n : ℕ} (hk : e "K" = D.K) (hn : e "N" = D.N)
    (hsz : sz.eval κ e = n) (hl : b * D.N + n ≤ limit D) (f : Mem D) :
    Steps D κ u e [wipe u b sz] f (altWiped f (b * D.N) n) := by
  have h0 : altWiped f (b * D.N) 0 = f := by funext i; simp [altWiped]
  suffices h : Steps D κ u e [wipe u b sz] (altWiped f (b * D.N) 0) (altWiped f (b * D.N) n) by
    rwa [h0] at h
  refine Steps.loop (v := fun j => altWiped f (b * D.N) j) hsz fun j hj => ?_
  have hr : (ix b [("fi", 1)]).eval κ (bindVar e "fi" j) = b * D.N + j := by
    simp [ix, Index.eval, Size.eval, bindVar, hn]
  have hk' : bindVar e "fi" j "K" = D.K := by simp [bindVar, hk]
  have c := Steps.cell (D := D) (κ := κ) (u := u) (a := .sub) (f := altWiped f (b * D.N) j)
    hk' hr (by omega) hr (by omega) hr (by omega) (by intro h; cases h)
  convert c using 1
  funext i
  simp only [altWiped, calcAt, sub_self, Function.update_apply]
  split_ifs <;> first | rfl | omega

/-- `reduce3` folds the length `3N` vector at `52N` into its first `N` cells. -/
theorem altReduce3 (r : Ready p D e) (f : Mem D) (v : Vec (ZMod D.q))
    (hv : Has f (52 * D.N) (3 * D.N) v) :
    ∃ g, Steps D κ u e [reduce3 u] f g ∧ Has g (52 * D.N) D.N (fold3 D.N v) ∧
      Region f g (52 * D.N) D.N (32 * D.N) 1 := by
  have hlim := r.reserve
  have hN := D.N_pos
  let I : ℕ → Mem D → Prop := fun j g =>
    (∀ i < j, g (52 * D.N + i) = fold3 D.N v i) ∧
    (∀ i, j ≤ i → i < 3 * D.N → g (52 * D.N + i) = v i) ∧
    Region f g (52 * D.N) D.N (32 * D.N) 1
  have hstep : ∀ j < D.N, ∀ w, I j w → ∃ w', Steps D κ u (bindVar e "fi" j)
      [instr u .sub (ix 52 [("fi",1)]) (ix 53 [("fi",1)]) (ix 32),
      instr u .add (ix 32) (ix 54 [("fi",1)]) (ix 52 [("fi",1)])] w w' ∧ I (j+1) w' := by
    intro j hj w ⟨w1, w2, w3⟩
    have hk' : bindVar e "fi" j "K" = D.K := by simp [bindVar, r.k]
    have e52 : (ix 52 [("fi",1)]).eval κ (bindVar e "fi" j) = 52 * D.N + j := by
      simp [ix, Index.eval, Size.eval, bindVar, r.n]
    have e53 : (ix 53 [("fi",1)]).eval κ (bindVar e "fi" j) = 52 * D.N + (D.N + j) := by
      simp [ix, Index.eval, Size.eval, bindVar, r.n]; try ring
    have e54 : (ix 54 [("fi",1)]).eval κ (bindVar e "fi" j) = 52 * D.N + (2 * D.N + j) := by
      simp [ix, Index.eval, Size.eval, bindVar, r.n]; try ring
    have e32 : (ix 32).eval κ (bindVar e "fi" j) = 32 * D.N := by
      simp [ix, Index.eval, Size.eval, bindVar, r.n]
    have c1 := Steps.cell (D := D) (κ := κ) (u := u) (a := .sub) (f := w)
      hk' e52 (by omega) e53 (by omega) e32 (by omega) (by intro h; cases h)
    have c2 := Steps.cell (D := D) (κ := κ) (u := u) (a := .add)
      (f := Function.update w (32 * D.N) (calcAt D .sub (w (52 * D.N + j)) (w (52 * D.N + (D.N + j)))))
      hk' e32 (by omega) e54 (by omega) e52 (by omega) (by intro h; cases h)
    refine ⟨_, Steps.append c1 c2, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), w1 i hi]
      · rw [Function.update_self]
        simp only [calcAt, Function.update_self,
          Function.update_of_ne (show 52 * D.N + (2 * D.N + i) ≠ 32 * D.N by omega)]
        rw [w2 i le_rfl (by omega), w2 (D.N + i) (by omega) (by omega),
          w2 (2 * D.N + i) (by omega) (by omega), fold3]
    · intro i hi hi3
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), w2 i (by omega) hi3]
    · intro i h1 h2
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), w3 i h1 h2]
  obtain ⟨g, hs, h1, -, h3⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fi")
    (sz := "N") (n := D.N)
    (ns := [instr u .sub (ix 52 [("fi",1)]) (ix 53 [("fi",1)]) (ix 32),
      instr u .add (ix 32) (ix 54 [("fi",1)]) (ix 52 [("fi",1)])]) (I := I)
    (by simp [Size.eval, r.n]) ⟨fun i h => absurd h (Nat.not_lt_zero _),
      fun i _ hi => hv i hi, fun _ _ _ => rfl⟩ hstep
  exact ⟨g, hs, h1, h3⟩

/-- `normalize` multiplies the first `N` cells at `52N` by `(2^(K-1))^(l+1)`. -/
theorem altNormalizeSteps (r : Ready p D e) (f : Mem D) (w : Vec (ZMod D.q))
    (hw : Has f (52 * D.N) D.N w) :
    ∃ g, Steps D κ u e [normalize u] f g ∧
      Has g (52 * D.N) D.N (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) * w i) ∧
      Inside f g (52 * D.N) D.N := by
  have hlim := r.reserve
  have hN := D.N_pos
  let I : ℕ → Mem D → Prop := fun c g =>
    Has g (52 * D.N) D.N (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ c * w i) ∧
      Inside f g (52 * D.N) D.N
  have hstep : ∀ c < p.l + 1, ∀ w0, I c w0 → ∃ w', Steps D κ u (bindVar e "fj" c)
      [repeatNode "fi" "N" [instr u .half (ix 52 [("fi",1)]) (ix 52 [("fi",1)])
        (ix 52 [("fi",1)])]] w0 w' ∧ I (c+1) w' := by
    intro c hc w0 ⟨w1, w2⟩
    have r' := r.of_bind "fj" c (by decide)
    let J : ℕ → Mem D → Prop := fun j g =>
      (∀ i < j, g (52 * D.N + i) = ((2 : ZMod D.q) ^ (D.K - 1)) ^ (c + 1) * w i) ∧
      (∀ i, j ≤ i → i < D.N → g (52 * D.N + i) = ((2 : ZMod D.q) ^ (D.K - 1)) ^ c * w i) ∧
      Inside f g (52 * D.N) D.N
    have hin : ∀ j < D.N, ∀ v, J j v → ∃ v', Steps D κ u (bindVar (bindVar e "fj" c) "fi" j)
        [instr u .half (ix 52 [("fi",1)]) (ix 52 [("fi",1)]) (ix 52 [("fi",1)])] v v' ∧
        J (j+1) v' := by
      intro j hj v ⟨v1, v2, v3⟩
      have hk' : bindVar (bindVar e "fj" c) "fi" j "K" = D.K := by simp [bindVar, r.k]
      have e52 : (ix 52 [("fi",1)]).eval κ (bindVar (bindVar e "fj" c) "fi" j) =
          52 * D.N + j := by
        simp [ix, Index.eval, Size.eval, bindVar, r.n]
      have c1 := Steps.cell (D := D) (κ := κ) (u := u) (a := .half) (f := v)
        hk' e52 (by omega) e52 (by omega) e52 (by omega) (by intro h; cases h)
      refine ⟨_, c1, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [Function.update_of_ne (by omega), v1 i hi]
        · rw [Function.update_self, calcAt, v2 i le_rfl hj, pow_succ]; ring
      · intro i hi hiN
        rw [Function.update_of_ne (by omega), v2 i (by omega) hiN]
      · intro i hi
        rw [Function.update_of_ne (by omega), v3 i hi]
    obtain ⟨g, hs, h1, h2, h3⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u)
      (e := bindVar e "fj" c) (i := "fi") (sz := "N") (n := D.N)
      (ns := [instr u .half (ix 52 [("fi",1)]) (ix 52 [("fi",1)]) (ix 52 [("fi",1)])]) (I := J)
      (by simp [Size.eval, r'.n]) ⟨fun i h => absurd h (Nat.not_lt_zero _),
        fun i _ hi => w1 i hi, w2⟩ hin
    exact ⟨g, hs, h1, h3⟩
  obtain ⟨g, hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fj")
    (sz := "flg") (n := p.l + 1)
    (ns := [repeatNode "fi" "N" [instr u .half (ix 52 [("fi",1)]) (ix 52 [("fi",1)])
      (ix 52 [("fi",1)])]]) (I := I)
    (by simp [Size.eval, r.power]) ⟨fun i hi => by simpa using hw i hi, Inside.refl _ _ _⟩ hstep
  exact ⟨g, hs, h1, h2⟩


theorem altSlot_bound (r : Ready p D e) {k t : ℕ} (hk : k < p.T) (ht : t < p.P) :
    k * p.P + t < 8 * D.N := by
  have := Nat.mul_le_mul_right p.P (show k + 1 ≤ p.T by omega)
  rw [Nat.succ_mul] at this
  have h8 := r.area
  omega

theorem altSpread_bound (r : Ready p D e) {s t : ℕ} (hs : s < p.T) (ht : t < p.M) :
    s * p.m + t < 3 * D.N := by
  have hT : p.T = 2 * p.B := rfl
  have hM : p.M = 2 * p.m := rfl
  have h1 := Nat.mul_le_mul_right p.m (show s + 1 ≤ 2 * p.B by omega)
  rw [add_mul, one_mul, mul_assoc] at h1
  have h2 : p.m ≤ p.B * p.m := Nat.le_mul_of_pos_left _ p.B_pos
  have := r.size
  omega

/-- Partial sums of `spread`. -/
def altSpreadUpTo (p : Plan) (v : ℕ → Vec (ZMod D.q)) (k i c : ℕ) : ZMod D.q :=
  (∑ s ∈ range k, ∑ t ∈ range p.M, if s * p.m + t = c then diff p (v s) t else 0) +
    ∑ t ∈ range i, if k * p.m + t = c then diff p (v k) t else 0

/-- `scatter` adds the folded halves of each slot at `8N` into the zeroed `3N` cells at `52N`. -/
theorem altScatter (r : Ready p D e) (f : Mem D) (v : ℕ → Vec (ZMod D.q))
    (hv : GridHas p f (8 * D.N) v) (hz : Has f (52 * D.N) (3 * D.N) (fun _ => 0)) :
    ∃ g, Steps D κ u e [scatter u] f g ∧ Has g (52 * D.N) (3 * D.N) (spread p v) ∧
      Region f g (52 * D.N) (3 * D.N) (32 * D.N) 1 := by
  have hlim := r.reserve
  have hN := D.N_pos
  have h8 := r.area
  have hPM : p.P = 2 * p.M := rfl
  let I : ℕ → Mem D → Prop := fun k g =>
    (∀ c < 3 * D.N, g (52 * D.N + c) = altSpreadUpTo p v k 0 c) ∧
      Region f g (52 * D.N) (3 * D.N) (32 * D.N) 1
  have hstep : ∀ k < p.T, ∀ w, I k w → ∃ w', Steps D κ u (bindVar e "fk" k)
      [repeatNode "fi" "fa"
        [instr u .sub (atSlot 8 "fk") (extra 8 "fa" [("fk","fp"),("fi",1)]) (ix 32),
         instr u .add (ix 52 [("fk","fm"),("fi",1)]) (ix 32) (ix 52 [("fk","fm"),("fi",1)])]]
      w w' ∧ I (k+1) w' := by
    intro k hk w ⟨w1, w2⟩
    let J : ℕ → Mem D → Prop := fun i g =>
      (∀ c < 3 * D.N, g (52 * D.N + c) = altSpreadUpTo p v k i c) ∧
        Region f g (52 * D.N) (3 * D.N) (32 * D.N) 1
    have hin : ∀ i < p.M, ∀ w, J i w → ∃ w', Steps D κ u (bindVar (bindVar e "fk" k) "fi" i)
        [instr u .sub (atSlot 8 "fk") (extra 8 "fa" [("fk","fp"),("fi",1)]) (ix 32),
         instr u .add (ix 52 [("fk","fm"),("fi",1)]) (ix 32) (ix 52 [("fk","fm"),("fi",1)])]
        w w' ∧ J (i+1) w' := by
      intro i hi w ⟨v1, v2⟩
      have hk' : bindVar (bindVar e "fk" k) "fi" i "K" = D.K := by simp [bindVar, r.k]
      have hb := altSpread_bound r hk hi
      have hs1 := altSlot_bound r hk (show i < p.P by omega)
      have hs2 := altSlot_bound r hk (show p.M + i < p.P by omega)
      have ea : (atSlot 8 "fk").eval κ (bindVar (bindVar e "fk" k) "fi" i) =
          8 * D.N + (k * p.P + i) := by
        simp [atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring
      have eb : (extra 8 "fa" [("fk","fp"),("fi",1)]).eval κ (bindVar (bindVar e "fk" k) "fi" i) =
          8 * D.N + (k * p.P + (p.M + i)) := by
        simp [extra, Index.eval, Size.eval, bindVar, r.n, r.period, r.aux]; ring
      have e32 : (ix 32).eval κ (bindVar (bindVar e "fk" k) "fi" i) = 32 * D.N := by
        simp [ix, Index.eval, Size.eval, bindVar, r.n]
      have e52 : (ix 52 [("fk","fm"),("fi",1)]).eval κ (bindVar (bindVar e "fk" k) "fi" i) =
          52 * D.N + (k * p.m + i) := by
        simp [ix, Index.eval, Size.eval, bindVar, r.n, r.m]; ring
      have c1 := Steps.cell (D := D) (κ := κ) (u := u) (a := .sub) (f := w)
        hk' ea (by omega) eb (by omega) e32 (by omega) (by intro h; cases h)
      have c2 := Steps.cell (D := D) (κ := κ) (u := u) (a := .add)
        (f := Function.update w (32 * D.N) (calcAt D .sub (w (8 * D.N + (k * p.P + i)))
          (w (8 * D.N + (k * p.P + (p.M + i))))))
        hk' e52 (by omega) e32 (by omega) e52 (by omega) (by intro h; cases h)
      refine ⟨_, Steps.append c1 c2, ?_, ?_⟩
      · intro c hc
        have ra : w (8 * D.N + (k * p.P + i)) = v k i := by
          rw [v2 _ (by omega) (by omega), ← hv k hk i (by omega)]; ring_nf
        have rb : w (8 * D.N + (k * p.P + (p.M + i))) = v k (p.M + i) := by
          rw [v2 _ (by omega) (by omega), ← hv k hk (p.M + i) (by omega)]; ring_nf
        by_cases hc' : k * p.m + i = c
        · subst hc'
          rw [Function.update_self]
          simp only [calcAt, Function.update_self,
            Function.update_of_ne (show 52 * D.N + (k * p.m + i) ≠ 32 * D.N by omega)]
          rw [v1 _ hc, ra, rb, altSpreadUpTo, altSpreadUpTo, sum_range_succ, if_pos rfl, diff]
          ring
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), v1 c hc,
            altSpreadUpTo, altSpreadUpTo, sum_range_succ, if_neg hc', add_zero]
      · intro c h1 h2
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), v2 c h1 h2]
    obtain ⟨g, hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u)
      (e := bindVar e "fk" k) (i := "fi") (sz := "fa") (n := p.M) (I := J)
      (by simp [Size.eval, bindVar, r.aux]) ⟨w1, w2⟩ hin
    refine ⟨g, hs, fun c hc => ?_, h2⟩
    rw [h1 c hc, altSpreadUpTo, altSpreadUpTo, sum_range_succ, range_zero, sum_empty, add_zero]
  obtain ⟨g, hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fk")
    (sz := "ft") (n := p.T) (I := I) (by simp [Size.eval, r.count])
    ⟨fun c hc => by simp [altSpreadUpTo, hz c hc], fun _ _ _ => rfl⟩ hstep
  refine ⟨g, hs, fun c hc => ?_, h2⟩
  rw [h1 c hc, altSpreadUpTo, range_zero, sum_empty, add_zero, spread]


theorem altSlot_inj {P k t j i : ℕ} (h : k * P + t = j * P + i) (ht : t < P) (hi : i < P) :
    k = j ∧ t = i := by
  rcases lt_trichotomy k j with hkj | rfl | hkj
  · have := Nat.mul_le_mul_right P (show k + 1 ≤ j by omega)
    rw [Nat.succ_mul] at this
    omega
  · omega
  · have := Nat.mul_le_mul_right P (show j + 1 ≤ k by omega)
    rw [Nat.succ_mul] at this
    omega

/-- `load` copies the blocks of the ring at `src N` into the zeroed slots at `0`. -/
theorem altLoad (r : Ready p D e) {src : ℕ} (hsrc : src = 56 ∨ src = 57) (f : Mem D)
    (x : Vec (ZMod D.q)) (h60 : f (60 * D.N) = 0) (hx : Has f (src * D.N) D.N x) :
    ∃ g, Steps D κ u e (load u src) f g ∧ GridHas p g 0 (chunk p x) ∧ Inside f g 0 (8 * D.N) := by
  have hlim := r.reserve
  have hN := D.N_pos
  have h8 := r.area
  have hPM : p.P = 2 * p.M := rfl
  have hMm : p.M = 2 * p.m := rfl
  have hBT : p.T = 2 * p.B := rfl
  have hsN : 56 * D.N ≤ src * D.N ∧ src * D.N ≤ 57 * D.N := by
    rcases hsrc with rfl | rfl <;> omega
  have hw := altWipe (D := D) (κ := κ) (u := u) (e := e) (b := 0) (sz := .mul 8 "N")
    (n := 8 * D.N) r.k r.n (by simp [Size.eval, r.n]) (by omega) f
  let I : ℕ → Mem D → Prop := fun j g =>
    (∀ k < p.T, ∀ t < p.P, g (k * p.P + t) = if k < j ∧ t < p.m then x (k * p.m + t) else 0) ∧
      Inside f g 0 (8 * D.N)
  have hstep : ∀ j < p.B, ∀ w, I j w → ∃ w', Steps D κ u (bindVar e "fj" j)
      [repeatNode "fi" "fm"
        [instr u .add (ix src [("fj","fm"),("fi",1)]) (ix 60) (ix 0 [("fj","fp"),("fi",1)])]]
      w w' ∧ I (j+1) w' := by
    intro j hj w ⟨w1, w2⟩
    let J : ℕ → Mem D → Prop := fun i g =>
      (∀ k < p.T, ∀ t < p.P, g (k * p.P + t) =
        if (k < j ∨ (k = j ∧ t < i)) ∧ t < p.m then x (k * p.m + t) else 0) ∧
        Inside f g 0 (8 * D.N)
    have hin : ∀ i < p.m, ∀ w, J i w → ∃ w', Steps D κ u (bindVar (bindVar e "fj" j) "fi" i)
        [instr u .add (ix src [("fj","fm"),("fi",1)]) (ix 60) (ix 0 [("fj","fp"),("fi",1)])]
        w w' ∧ J (i+1) w' := by
      intro i hi w ⟨v1, v2⟩
      have hk' : bindVar (bindVar e "fj" j) "fi" i "K" = D.K := by simp [bindVar, r.k]
      have hjm : j * p.m + i < D.N := by
        have := Nat.mul_le_mul_right p.m (show j + 1 ≤ p.B by omega)
        rw [Nat.succ_mul] at this
        have := r.size
        omega
      have hs1 := altSlot_bound r (show j < p.T by omega) (show i < p.P by omega)
      have es : (ix src [("fj","fm"),("fi",1)]).eval κ (bindVar (bindVar e "fj" j) "fi" i) =
          src * D.N + (j * p.m + i) := by
        simp [ix, Index.eval, Size.eval, bindVar, r.n, r.m]; ring
      have e60 : (ix 60).eval κ (bindVar (bindVar e "fj" j) "fi" i) = 60 * D.N := by
        simp [ix, Index.eval, Size.eval, bindVar, r.n]
      have e0 : (ix 0 [("fj","fp"),("fi",1)]).eval κ (bindVar (bindVar e "fj" j) "fi" i) =
          j * p.P + i := by
        simp [ix, Index.eval, Size.eval, bindVar, r.period]; ring
      have c1 := Steps.cell (D := D) (κ := κ) (u := u) (a := .add) (f := w)
        hk' es (by omega) e60 (by omega) e0 (by omega) (by intro h; cases h)
      refine ⟨_, c1, ?_, ?_⟩
      · intro k hk t ht
        by_cases he : k * p.P + t = j * p.P + i
        · obtain ⟨rfl, rfl⟩ := altSlot_inj he ht (by omega)
          rw [he, Function.update_self, calcAt, v2 _ (by omega), v2 _ (by omega), h60,
            hx _ hjm, add_zero, if_pos ⟨Or.inr ⟨rfl, Nat.lt_succ_self _⟩, hi⟩]
        · rw [Function.update_of_ne he, v1 k hk t ht]
          congr 1
          apply propext
          constructor
          · rintro ⟨h1 | ⟨rfl, h2⟩, h3⟩
            · exact ⟨Or.inl h1, h3⟩
            · exact ⟨Or.inr ⟨rfl, by omega⟩, h3⟩
          · rintro ⟨h1 | ⟨rfl, h2⟩, h3⟩
            · exact ⟨Or.inl h1, h3⟩
            · refine ⟨Or.inr ⟨rfl, ?_⟩, h3⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | rfl
              · exact h
              · exact absurd rfl he
      · intro c hc
        rw [Function.update_of_ne (by omega), v2 c hc]
    obtain ⟨g, hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u)
      (e := bindVar e "fj" j) (i := "fi") (sz := "fm") (n := p.m) (I := J)
      (by simp [Size.eval, bindVar, r.m])
      ⟨fun k hk t ht => by
        rw [w1 k hk t ht]
        congr 1
        apply propext
        constructor
        · rintro ⟨h1, h3⟩; exact ⟨Or.inl h1, h3⟩
        · rintro ⟨h1 | ⟨_, h2⟩, h3⟩
          · exact ⟨h1, h3⟩
          · omega, w2⟩ hin
    refine ⟨g, hs, fun k hk t ht => ?_, h2⟩
    rw [h1 k hk t ht]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1 | ⟨rfl, _⟩, h3⟩
      · exact ⟨by omega, h3⟩
      · exact ⟨by omega, h3⟩
    · rintro ⟨h1, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | rfl
      · exact ⟨Or.inl h, h3⟩
      · exact ⟨Or.inr ⟨rfl, h3⟩, h3⟩
  obtain ⟨g, hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fj")
    (sz := "fb") (n := p.B) (I := I) (f := altWiped f (0 * D.N) (8 * D.N))
    (by simp [Size.eval, r.b])
    ⟨fun k hk t ht => by
      have := altSlot_bound r hk ht
      simp [altWiped]; omega,
     fun c hc => by simp [altWiped]; omega⟩ hstep
  refine ⟨g, Steps.cons hw hs, fun k hk t ht => ?_, h2⟩
  rw [Nat.zero_add, h1 k hk t ht, chunk]


/-! ### Generic single loops over `fi` -/

theorem altZeroGen {E : Env} {sz : Size} {n δ : ℕ} {I : Index} (hk : E "K" = D.K)
    (hsz : sz.eval κ E = n) (hI : ∀ i, I.eval κ (bindVar E "fi" i) = δ + i)
    (hl : δ + n ≤ limit D) (w : Mem D) :
    ∃ w', Steps D κ u E [repeatNode "fi" sz [instr u .sub I I I]] w w' ∧
      (∀ t < n, w' (δ + t) = 0) ∧ ∀ c, (c < δ ∨ δ + n ≤ c) → w' c = w c := by
  let J : ℕ → Mem D → Prop := fun i g =>
    (∀ t < i, g (δ + t) = 0) ∧ ∀ c, (c < δ ∨ δ + i ≤ c) → g c = w c
  have hin : ∀ i < n, ∀ g, J i g → ∃ g', Steps D κ u (bindVar E "fi" i)
      [instr u .sub I I I] g g' ∧ J (i+1) g' := by
    intro i hi g ⟨g1, g2⟩
    have hk' : bindVar E "fi" i "K" = D.K := by simp [bindVar, hk]
    have c1 := Steps.cell (D := D) (κ := κ) (u := u) (a := .sub) (f := g)
      hk' (hI i) (by omega) (hI i) (by omega) (hI i) (by omega) (by intro h; cases h)
    refine ⟨_, c1, fun t ht => ?_, fun c hc => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · rw [Function.update_of_ne (by omega), g1 t ht]
      · rw [Function.update_self, calcAt, sub_self]
    · rw [Function.update_of_ne (by omega), g2 c (by omega)]
  obtain ⟨g, hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := E) (i := "fi")
    (sz := sz) (n := n) (I := J) (f := w) hsz ⟨fun t h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩ hin
  exact ⟨g, hs, h1, h2⟩

theorem altCopy2 {E : Env} {sz : Size} {n α β γ : ℕ} {A B C1 C2 : Index} (hk : E "K" = D.K)
    (hsz : sz.eval κ E = n)
    (hA : ∀ i, A.eval κ (bindVar E "fi" i) = α + i)
    (hB : ∀ i, B.eval κ (bindVar E "fi" i) = β + i)
    (hC1 : ∀ i, C1.eval κ (bindVar E "fi" i) = γ + i)
    (hC2 : ∀ i, C2.eval κ (bindVar E "fi" i) = γ + n + i)
    (hlA : α + n ≤ limit D) (hlB : β + n ≤ limit D) (hlC : γ + 2 * n ≤ limit D)
    (hdA : α + n ≤ γ ∨ γ + 2 * n ≤ α) (hdB : β + n ≤ γ ∨ γ + 2 * n ≤ β) (w : Mem D) :
    ∃ w', Steps D κ u E [repeatNode "fi" sz [instr u .add A B C1, instr u .add A B C2]] w w' ∧
      (∀ t < n, w' (γ + t) = w (α + t) + w (β + t) ∧ w' (γ + n + t) = w (α + t) + w (β + t)) ∧
      ∀ c, (c < γ ∨ γ + 2 * n ≤ c) → w' c = w c := by
  let J : ℕ → Mem D → Prop := fun i g =>
    (∀ t < i, g (γ + t) = w (α + t) + w (β + t) ∧ g (γ + n + t) = w (α + t) + w (β + t)) ∧
      (∀ t, i ≤ t → t < n → g (γ + t) = w (γ + t) ∧ g (γ + n + t) = w (γ + n + t)) ∧
      ∀ c, (c < γ ∨ γ + 2 * n ≤ c) → g c = w c
  have hin : ∀ i < n, ∀ g, J i g → ∃ g', Steps D κ u (bindVar E "fi" i)
      [instr u .add A B C1, instr u .add A B C2] g g' ∧ J (i+1) g' := by
    intro i hi g ⟨g1, g2, g3⟩
    have hk' : bindVar E "fi" i "K" = D.K := by simp [bindVar, hk]
    have c1 := Steps.cell (D := D) (κ := κ) (u := u) (a := .add) (f := g)
      hk' (hA i) (by omega) (hB i) (by omega) (hC1 i) (by omega) (by intro h; cases h)
    have c2 := Steps.cell (D := D) (κ := κ) (u := u) (a := .add)
      (f := Function.update g (γ + i) (calcAt D .add (g (α + i)) (g (β + i))))
      hk' (hA i) (by omega) (hB i) (by omega) (hC2 i) (by omega) (by intro h; cases h)
    have ra : g (α + i) = w (α + i) := g3 _ (by omega)
    have rb : g (β + i) = w (β + i) := g3 _ (by omega)
    refine ⟨_, Steps.append c1 c2, fun t ht => ?_, fun t ht htn => ?_, fun c hc => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact g1 t ht
      · rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), calcAt,
          ra, rb]
        exact ⟨rfl, rfl⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact g2 t (by omega) htn
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), g3 c hc]
  obtain ⟨g, hs, h1, -, h3⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := E) (i := "fi")
    (sz := sz) (n := n) (I := J) (f := w) hsz ⟨fun t h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩ hin
  exact ⟨g, hs, h1, h3⟩

theorem altPullGen {E : Env} {sz : Size} {n δ z : ℕ} {σ : ℕ → ℕ} {S Z T : Index}
    (hk : E "K" = D.K) (hsz : sz.eval κ E = n)
    (hS : ∀ i, S.eval κ (bindVar E "fi" i) = σ i) (hσ : ∀ i < n, σ i < limit D)
    (hσd : ∀ i < n, σ i < δ ∨ δ + n ≤ σ i)
    (hZ : ∀ i, Z.eval κ (bindVar E "fi" i) = z) (hz : z < δ ∨ δ + n ≤ z) (hzl : z < limit D)
    (hT : ∀ i, T.eval κ (bindVar E "fi" i) = δ + i) (hl : δ + n ≤ limit D)
    (w : Mem D) (hw0 : w z = 0) :
    ∃ w', Steps D κ u E [repeatNode "fi" sz [instr u .add S Z T]] w w' ∧
      (∀ t < n, w' (δ + t) = w (σ t)) ∧ ∀ c, (c < δ ∨ δ + n ≤ c) → w' c = w c := by
  let J : ℕ → Mem D → Prop := fun i g =>
    (∀ t < i, g (δ + t) = w (σ t)) ∧ ∀ c, (c < δ ∨ δ + i ≤ c) → g c = w c
  have hin : ∀ i < n, ∀ g, J i g → ∃ g', Steps D κ u (bindVar E "fi" i)
      [instr u .add S Z T] g g' ∧ J (i+1) g' := by
    intro i hi g ⟨g1, g2⟩
    have hk' : bindVar E "fi" i "K" = D.K := by simp [bindVar, hk]
    have c1 := Steps.cell (D := D) (κ := κ) (u := u) (a := .add) (f := g)
      hk' (hS i) (hσ i hi) (hZ i) hzl (hT i) (by omega) (by intro h; cases h)
    refine ⟨_, c1, fun t ht => ?_, fun c hc => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · rw [Function.update_of_ne (by omega), g1 t ht]
      · rw [Function.update_self, calcAt, g2 _ (by rcases hσd t hi with h | h <;> omega),
          g2 _ (by omega), hw0, add_zero]
    · rw [Function.update_of_ne (by omega), g2 c (by omega)]
  obtain ⟨g, hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := E) (i := "fi")
    (sz := sz) (n := n) (I := J) (f := w) hsz ⟨fun t h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩ hin
  exact ⟨g, hs, h1, h2⟩


/-! ### One Horner step and a whole pass -/

theorem altRegion_trans {R : Type*} {f g h : Vec R} {b n c m b' n' : ℕ}
    (h1 : Region f g b n c m) (h2 : Region g h b' n' c m) (hb : b ≤ b') (hn : b' + n' ≤ b + n) :
    Region f h b n c m := fun i hi hc => (h2 i (by omega) hc).trans (h1 i hi hc)

/-- `feed` then `pull` replace slot `k` of `dst` by the rotation of its sum with slot `j` of `src`. -/
theorem altHornerStep (r : Ready p D e) (inv : Bool) {src dst k j : ℕ} (hs : src ≤ 24) (hd : dst ≤ 24)
    (hk : k < p.T) (w : Mem D) (S Xj : Vec (ZMod D.q))
    (hS : Has w (dst * D.N + k * p.P) p.P S) (hX : Has w (src * D.N + j * p.P) p.P Xj)
    (hjT : j < p.T) (h60 : w (60 * D.N) = 0) :
    ∃ w', Steps D κ u (bindVar (bindVar e "fk" k) "fj" j) [feed u inv src dst, pull u inv dst] w w' ∧
      Has w' (dst * D.N + k * p.P) p.P (rotate p inv k (fun i => S i + Xj i)) ∧
      Region w w' (dst * D.N + k * p.P) p.P (36 * D.N) (12 * D.N) := by
  have hlim := r.reserve
  have hN := D.N_pos
  have h8 := r.area
  have hW := r.width
  have hP := p.P_pos
  have ha := p.shift_lt hk
  have hsl := altSlot_bound r hk (show 0 < p.P from hP)
  have hsl' := altSlot_bound r hjT (show 0 < p.P from hP)
  have hdN : dst * D.N ≤ 24 * D.N := Nat.mul_le_mul_right _ hd
  have hsN : src * D.N ≤ 24 * D.N := Nat.mul_le_mul_right _ hs
  have hkP : k * p.P + p.P ≤ 8 * D.N := by
    have := Nat.mul_le_mul_right p.P (show k + 1 ≤ p.T by omega); rw [Nat.succ_mul] at this; omega
  have hjP : j * p.P + p.P ≤ 8 * D.N := by
    have := Nat.mul_le_mul_right p.P (show j + 1 ≤ p.T by omega); rw [Nat.succ_mul] at this; omega
  set E := bindVar (bindVar e "fk" k) "fj" j with hE
  have hK : E "K" = D.K := by simp [hE, bindVar, r.k]
  have hfp : ("fp" : Size).eval κ E = p.P := by simp [hE, Size.eval, bindVar, r.period]
  have eA : ∀ i, (atSlot dst "fk").eval κ (bindVar E "fi" i) = (dst * D.N + k * p.P) + i := by
    intro i; simp [hE, atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring
  have eB : ∀ i, (atSlot src "fj").eval κ (bindVar E "fi" i) = (src * D.N + j * p.P) + i := by
    intro i; simp [hE, atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring
  have e60 : ∀ i, (ix 60).eval κ (bindVar E "fi" i) = 60 * D.N := by
    intro i; simp [hE, ix, Index.eval, Size.eval, bindVar, r.n]
  -- the feed loop
  let γ := 36 * D.N + (if inv then 0 else k * p.step)
  have hγ : γ + 2 * p.P ≤ 48 * D.N := by
    simp only [γ]; split <;> omega
  obtain ⟨w1, s1, b1, f1⟩ : ∃ w1, Steps D κ u E [feed u inv src dst] w w1 ∧
      (∀ t < p.P, w1 (γ + t) = w (dst * D.N + k * p.P + t) + w (src * D.N + j * p.P + t) ∧
        w1 (γ + p.P + t) = w (dst * D.N + k * p.P + t) + w (src * D.N + j * p.P + t)) ∧
      ∀ c, (c < γ ∨ γ + 2 * p.P ≤ c) → w1 c = w c := by
    cases inv
    · exact altCopy2 hK hfp eA eB
        (fun i => by simp [γ, hE, ix, Index.eval, Size.eval, bindVar, r.n, r.shift]; ring)
        (fun i => by simp [γ, hE, extra, Index.eval, Size.eval, bindVar, r.n, r.shift, r.period]; ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) w
    · exact altCopy2 hK hfp eA eB
        (fun i => by simp [γ, hE, ix, Index.eval, Size.eval, bindVar, r.n])
        (fun i => by simp [γ, hE, extra, Index.eval, Size.eval, bindVar, r.n, r.period])
        (by omega) (by omega) (by omega) (by omega) (by omega) w
  -- the pull loop
  let σ : ℕ → ℕ := fun i => 36 * D.N + (if inv then k * p.step + i else p.P + i)
  have hσ : ∀ i < p.P, γ ≤ σ i ∧ σ i < γ + 2 * p.P := by
    intro i hi; simp only [γ, σ]; split <;> omega
  obtain ⟨w2, s2, b2, f2⟩ : ∃ w2, Steps D κ u E [pull u inv dst] w1 w2 ∧
      (∀ t < p.P, w2 (dst * D.N + k * p.P + t) = w1 (σ t)) ∧
      ∀ c, (c < dst * D.N + k * p.P ∨ dst * D.N + k * p.P + p.P ≤ c) → w2 c = w1 c := by
    have h60' : w1 (60 * D.N) = 0 := by rw [f1 _ (by omega), h60]
    cases inv
    · exact altPullGen hK hfp
        (fun i => by simp [σ, hE, extra, Index.eval, Size.eval, bindVar, r.n, r.period]; ring)
        (fun i hi => by have := hσ i hi; omega) (fun i hi => by have := hσ i hi; omega)
        e60 (by omega) (by omega) eA (by omega) w1 h60'
    · exact altPullGen hK hfp
        (fun i => by simp [σ, hE, ix, Index.eval, Size.eval, bindVar, r.n, r.shift]; ring)
        (fun i hi => by have := hσ i hi; omega) (fun i hi => by have := hσ i hi; omega)
        e60 (by omega) (by omega) eA (by omega) w1 h60'
  refine ⟨w2, Steps.append s1 s2, fun t ht => ?_, fun c hc1 hc2 => ?_⟩
  · rw [b2 t ht]
    have hread : ∀ c, c < p.P → w1 (γ + c) = S c + Xj c ∧ w1 (γ + p.P + c) = S c + Xj c := by
      intro c hc
      rw [(b1 c hc).1, (b1 c hc).2, hS c hc, hX c hc]
      exact ⟨rfl, rfl⟩
    cases inv
    · simp only [σ, rotate, right, Bool.false_eq_true, ite_false]
      by_cases h : t < k * p.step
      · rw [if_pos h, show 36 * D.N + (p.P + t) = 36 * D.N + k * p.step + (t + p.P - k * p.step)
          by omega]
        exact (hread _ (by omega)).1
      · rw [if_neg h, show 36 * D.N + (p.P + t) = 36 * D.N + k * p.step + p.P + (t - k * p.step)
          by omega]
        exact (hread _ (by omega)).2
    · simp only [σ, rotate, left, ite_true]
      by_cases h : t + k * p.step < p.P
      · rw [if_pos h, show 36 * D.N + (k * p.step + t) = 36 * D.N + 0 + (t + k * p.step) by omega]
        exact (hread _ h).1
      · rw [if_neg h, show 36 * D.N + (k * p.step + t) =
          36 * D.N + 0 + p.P + (t + k * p.step - p.P) by omega]
        exact (hread _ (by omega)).2
  · rw [f2 c hc1, f1 c (by simp only [γ] at hγ ⊢; split at hγ <;> split <;> omega)]


/-- **A whole pass** computes the transform of the slots of `src` into the slots of `dst`. Only the
slots of `dst` and the scratch `[36N, 48N)` change. -/
theorem altPass (r : Ready p D e) (inv : Bool) {src dst : ℕ} (hs : src ≤ 24) (hd : dst ≤ 24)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0) (hne : src ≠ dst) (f : Mem D)
    (X : ℕ → Vec (ZMod D.q)) (hX : GridHas p f (src * D.N) X) (h60 : f (60 * D.N) = 0) :
    ∃ g, Steps D κ u e [pass u inv src dst] f g ∧ GridHas p g (dst * D.N) (trans p inv X) ∧
      Region f g (dst * D.N) (8 * D.N) (36 * D.N) (12 * D.N) := by
  have hlim := r.reserve
  have hN := D.N_pos
  have h8 := r.area
  have hP := p.P_pos
  have hdN : dst * D.N ≤ 24 * D.N := Nat.mul_le_mul_right _ hd
  have hsN : src * D.N ≤ 24 * D.N := Nat.mul_le_mul_right _ hs
  have hsd : src * D.N + 8 * D.N ≤ dst * D.N ∨ dst * D.N + 8 * D.N ≤ src * D.N := by
    rcases (show src + 8 ≤ dst ∨ dst + 8 ≤ src by omega) with h | h
    · left; have := Nat.mul_le_mul_right D.N h; rw [add_mul] at this; exact this
    · right; have := Nat.mul_le_mul_right D.N h; rw [add_mul] at this; exact this
  have hslot : ∀ k < p.T, k * p.P + p.P ≤ 8 * D.N := by
    intro k hk
    have := Nat.mul_le_mul_right p.P (show k + 1 ≤ p.T by omega); rw [Nat.succ_mul] at this; omega
  let I : ℕ → Mem D → Prop := fun k g =>
    (∀ k' < k, Has g (dst * D.N + k' * p.P) p.P (trans p inv X k')) ∧
      Region f g (dst * D.N) (8 * D.N) (36 * D.N) (12 * D.N)
  have hstep : ∀ k < p.T, ∀ g, I k g → ∃ g', Steps D κ u (bindVar e "fk" k)
      [repeatNode "fi" "fp" [instr u .sub (atSlot dst "fk") (atSlot dst "fk") (atSlot dst "fk")],
       repeatNode "fj" "ft" [feed u inv src dst, pull u inv dst]] g g' ∧ I (k+1) g' := by
    intro k hk g ⟨g1, g2⟩
    have hkP := hslot k hk
    set δ := dst * D.N + k * p.P with hδ
    have r' := r.of_bind "fk" k (by decide)
    obtain ⟨g0, s0, z0, f0⟩ := altZeroGen (D := D) (κ := κ) (u := u) (E := bindVar e "fk" k)
      (sz := "fp") (n := p.P) (δ := δ) (I := atSlot dst "fk") r'.k
      (by simp [Size.eval, r'.period])
      (fun i => by simp [hδ, atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring)
      (by omega) g
    let J : ℕ → Mem D → Prop := fun j h =>
      Has h δ p.P (horner p inv X k j) ∧
        Region f h (dst * D.N) (8 * D.N) (36 * D.N) (12 * D.N) ∧
        ∀ k' < k, Has h (dst * D.N + k' * p.P) p.P (trans p inv X k')
    have hin : ∀ j < p.T, ∀ h, J j h → ∃ h', Steps D κ u (bindVar (bindVar e "fk" k) "fj" j)
        [feed u inv src dst, pull u inv dst] h h' ∧ J (j+1) h' := by
      intro j hj h ⟨j1, j2, j3⟩
      have hjP := hslot j hj
      have hXj : Has h (src * D.N + j * p.P) p.P (X j) := by
        intro t ht
        rw [j2 _ (by omega) (by omega)]
        exact hX j hj t ht
      have h60' : h (60 * D.N) = 0 := by rw [j2 _ (by omega) (by omega), h60]
      obtain ⟨h', s', b', f'⟩ := altHornerStep (κ := κ) (u := u) r inv hs hd hk h
        (horner p inv X k j) (X j) j1 hXj hj h60'
      refine ⟨h', s', b', altRegion_trans j2 f' (by omega) (by omega), fun k' hk' t ht => ?_⟩
      have := Nat.mul_le_mul_right p.P (show k' + 1 ≤ k by omega)
      rw [Nat.succ_mul] at this
      rw [f' _ (by omega) (by omega)]
      exact j3 k' hk' t ht
    obtain ⟨h, hs', h1, h2, h3⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u)
      (e := bindVar e "fk" k) (i := "fj") (sz := "ft") (n := p.T) (I := J) (f := g0)
      (by simp [Size.eval, r'.count])
      ⟨fun t ht => by rw [z0 t ht]; rfl,
       fun c hc1 hc2 => by rw [f0 c (by omega), g2 c hc1 hc2],
       fun k' hk' t ht => by
        have := Nat.mul_le_mul_right p.P (show k' + 1 ≤ k by omega)
        rw [Nat.succ_mul] at this
        rw [f0 _ (by omega)]
        exact g1 k' hk' t ht⟩ hin
    refine ⟨h, Steps.cons s0 hs', fun k' hk' t ht => ?_, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
    · exact h3 k' hk' t ht
    · exact h1 t ht
  obtain ⟨g, hs', h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fk")
    (sz := "ft") (n := p.T) (I := I) (f := f) (by simp [Size.eval, r.count])
    ⟨fun k' h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ hstep
  refine ⟨g, ?_, fun k hk => h1 k hk, h2⟩
  simpa [pass] using hs'


/-! ### The pointwise products -/

theorem altAddGen {E : Env} {sz : Size} {n α β γ : ℕ} {A B C : Index} (hk : E "K" = D.K)
    (hsz : sz.eval κ E = n)
    (hA : ∀ i, A.eval κ (bindVar E "fi" i) = α + i)
    (hB : ∀ i, B.eval κ (bindVar E "fi" i) = β + i)
    (hC : ∀ i, C.eval κ (bindVar E "fi" i) = γ + i)
    (hlA : α + n ≤ limit D) (hlB : β + n ≤ limit D) (hlC : γ + n ≤ limit D)
    (hdA : α + n ≤ γ ∨ γ + n ≤ α) (hdB : β + n ≤ γ ∨ γ + n ≤ β) (w : Mem D) :
    ∃ w', Steps D κ u E [repeatNode "fi" sz [instr u .add A B C]] w w' ∧
      (∀ t < n, w' (γ + t) = w (α + t) + w (β + t)) ∧
      ∀ c, (c < γ ∨ γ + n ≤ c) → w' c = w c := by
  let J : ℕ → Mem D → Prop := fun i g =>
    (∀ t < i, g (γ + t) = w (α + t) + w (β + t)) ∧ ∀ c, (c < γ ∨ γ + i ≤ c) → g c = w c
  have hin : ∀ i < n, ∀ g, J i g → ∃ g', Steps D κ u (bindVar E "fi" i)
      [instr u .add A B C] g g' ∧ J (i+1) g' := by
    intro i hi g ⟨g1, g2⟩
    have hk' : bindVar E "fi" i "K" = D.K := by simp [bindVar, hk]
    have c1 := Steps.cell (D := D) (κ := κ) (u := u) (a := .add) (f := g)
      hk' (hA i) (by omega) (hB i) (by omega) (hC i) (by omega) (by intro h; cases h)
    refine ⟨_, c1, fun t ht => ?_, fun c hc => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · rw [Function.update_of_ne (by omega), g1 t ht]
      · rw [Function.update_self, calcAt, g2 _ (by omega), g2 _ (by omega)]
    · rw [Function.update_of_ne (by omega), g2 c (by omega)]
  obtain ⟨g, hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := E) (i := "fi")
    (sz := sz) (n := n) (I := J) (f := w) hsz ⟨fun t h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩ hin
  exact ⟨g, hs, h1, h2⟩

/-- Partial sums of `raw`: complete rows below `i`, then `j` terms of row `i`. -/
def altRawUpTo (p : Plan) (x y : Vec (ZMod D.q)) (i j c : ℕ) : ZMod D.q :=
  (∑ a ∈ range i, ∑ b ∈ range p.P, if a + b = c then x a * y b else 0) +
    ∑ b ∈ range j, if i + b = c then x i * y b else 0

/-- `grid` accumulates the ordinary product of slot `k` of `8N` and `16N` at `36N`. -/
theorem altGrid (r : Ready p D e) {k : ℕ} (hk : k < p.T) (w : Mem D) (x y : Vec (ZMod D.q))
    (hx : Has w (8 * D.N + k * p.P) p.P x) (hy : Has w (16 * D.N + k * p.P) p.P y)
    (hz : ∀ c < 2 * p.P, w (36 * D.N + c) = 0) (hshort : ∀ i < p.P, zabs (x i) ≤ D.K) :
    ∃ w', Steps D κ u (bindVar e "fk" k) [grid u] w w' ∧
      (∀ c < 2 * p.P, w' (36 * D.N + c) = raw p x y c) ∧
      ∀ c, (c < 32 * D.N ∨ 48 * D.N ≤ c) → w' c = w c := by
  have hlim := r.reserve
  have hN := D.N_pos
  have h8 := r.area
  have hW := r.width
  have hP := p.P_pos
  have hkP : k * p.P + p.P ≤ 8 * D.N := by
    have := Nat.mul_le_mul_right p.P (show k + 1 ≤ p.T by omega); rw [Nat.succ_mul] at this; omega
  let J : ℕ → ℕ → Mem D → Prop := fun i j h =>
    (∀ c < 2 * p.P, h (36 * D.N + c) = altRawUpTo p x y i j c) ∧
      ∀ c, (c < 32 * D.N ∨ 48 * D.N ≤ c) → h c = w c
  have hcell : ∀ i < p.P, ∀ j < p.P, ∀ h, J i j h → ∃ h', Steps D κ u
      (bindVar (bindVar (bindVar e "fk" k) "fi" i) "fj" j)
      [instr u .mul (atSlot 8 "fk") (ix 16 [("fk","fp"),("fj",1)]) (ix 32),
       instr u .add (ix 36 [("fi",1),("fj",1)]) (ix 32) (ix 36 [("fi",1),("fj",1)])] h h' ∧
      J i (j+1) h' := by
    intro i hi j hj h ⟨h1, h2⟩
    set E := bindVar (bindVar (bindVar e "fk" k) "fi" i) "fj" j with hE
    have hK : E "K" = D.K := by simp [hE, bindVar, r.k]
    have ea : (atSlot 8 "fk").eval κ E = 8 * D.N + k * p.P + i := by
      simp [hE, atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring
    have eb : (ix 16 [("fk","fp"),("fj",1)]).eval κ E = 16 * D.N + k * p.P + j := by
      simp [hE, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring
    have e32 : (ix 32).eval κ E = 32 * D.N := by
      simp [hE, ix, Index.eval, Size.eval, bindVar, r.n]
    have e36 : (ix 36 [("fi",1),("fj",1)]).eval κ E = 36 * D.N + (i + j) := by
      simp [hE, ix, Index.eval, Size.eval, bindVar, r.n]
    have rx : h (8 * D.N + k * p.P + i) = x i := by
      rw [h2 _ (by omega), ← hx i hi]
    have ry : h (16 * D.N + k * p.P + j) = y j := by
      rw [h2 _ (by omega), ← hy j hj]
    have c1 := Steps.cell (D := D) (κ := κ) (u := u) (a := .mul) (f := h)
      hK ea (by omega) eb (by omega) e32 (by omega) (fun _ => by rw [rx]; exact hshort i hi)
    have c2 := Steps.cell (D := D) (κ := κ) (u := u) (a := .add)
      (f := Function.update h (32 * D.N) (calcAt D .mul (h (8 * D.N + k * p.P + i))
        (h (16 * D.N + k * p.P + j))))
      hK e36 (by omega) e32 (by omega) e36 (by omega) (by intro h; cases h)
    refine ⟨_, Steps.append c1 c2, fun c hc => ?_, fun c hc => ?_⟩
    · by_cases he : i + j = c
      · subst he
        rw [Function.update_self, calcAt, Function.update_of_ne (by omega), h1 _ hc,
          Function.update_self, calcAt, rx, ry, altRawUpTo, altRawUpTo, sum_range_succ,
          if_pos rfl, add_assoc]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h1 c hc,
          altRawUpTo, altRawUpTo, sum_range_succ, if_neg he, add_zero]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h2 c hc]
  have hrow : ∀ i < p.P, ∀ h, J i 0 h → ∃ h', Steps D κ u
      (bindVar (bindVar e "fk" k) "fi" i)
      [repeatNode "fj" "fp"
        [instr u .mul (atSlot 8 "fk") (ix 16 [("fk","fp"),("fj",1)]) (ix 32),
         instr u .add (ix 36 [("fi",1),("fj",1)]) (ix 32) (ix 36 [("fi",1),("fj",1)])]] h h' ∧
      J (i+1) 0 h' := by
    intro i hi h hJ
    obtain ⟨h', hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u)
      (e := bindVar (bindVar e "fk" k) "fi" i) (i := "fj") (sz := "fp") (n := p.P)
      (I := J i) (f := h) (by simp [Size.eval, bindVar, r.period]) hJ (hcell i hi)
    refine ⟨h', hs, fun c hc => ?_, h2⟩
    rw [h1 c hc, altRawUpTo, altRawUpTo, sum_range_succ, range_zero, sum_empty, add_zero]
  obtain ⟨h, hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u)
    (e := bindVar e "fk" k) (i := "fi") (sz := "fp") (n := p.P)
    (I := fun i h => J i 0 h) (f := w) (by simp [Size.eval, bindVar, r.period])
    ⟨fun c hc => by rw [hz c hc]; simp [altRawUpTo], fun _ _ => rfl⟩ hrow
  refine ⟨h, by simpa [grid] using hs, fun c hc => ?_, h2⟩
  rw [h1 c hc, altRawUpTo, range_zero, sum_empty, add_zero, raw]

/-- **The pointwise cyclic products** of the slots at `8N` and `16N`, stored at `24N`. -/
theorem altPointwise (r : Ready p D e) (f : Mem D) (X Y : ℕ → Vec (ZMod D.q))
    (hX : GridHas p f (8 * D.N) X) (hY : GridHas p f (16 * D.N) Y)
    (hshort : ∀ k < p.T, ∀ i < p.P, zabs (X k i) ≤ D.K) :
    ∃ g, Steps D κ u e [pointwise u] f g ∧
      GridHas p g (24 * D.N) (fun k => cyclic p (X k) (Y k)) ∧ Inside f g (24 * D.N) (24 * D.N) := by
  have hlim := r.reserve
  have hN := D.N_pos
  have h8 := r.area
  have hW := r.width
  have hP := p.P_pos
  have hslot : ∀ k < p.T, k * p.P + p.P ≤ 8 * D.N := by
    intro k hk
    have := Nat.mul_le_mul_right p.P (show k + 1 ≤ p.T by omega); rw [Nat.succ_mul] at this; omega
  let I : ℕ → Mem D → Prop := fun k g =>
    (∀ k' < k, Has g (24 * D.N + k' * p.P) p.P (cyclic p (X k') (Y k'))) ∧
      Inside f g (24 * D.N) (24 * D.N)
  have hstep : ∀ k < p.T, ∀ g, I k g → ∃ g', Steps D κ u (bindVar e "fk" k)
      [wipe u 36 (.mul 2 "fp"), grid u,
       repeatNode "fi" "fp"
        [instr u .add (ix 36 [("fi",1)]) (extra 36 "fp" [("fi",1)]) (atSlot 24 "fk")]] g g' ∧
      I (k+1) g' := by
    intro k hk g ⟨g1, g2⟩
    have hkP := hslot k hk
    have r' := r.of_bind "fk" k (by decide)
    have s0 := altWipe (D := D) (κ := κ) (u := u) (e := bindVar e "fk" k) (b := 36)
      (sz := .mul 2 "fp") (n := 2 * p.P) r'.k r'.n (by simp [Size.eval, r'.period])
      (by omega) g
    set g0 := altWiped g (36 * D.N) (2 * p.P) with hg0
    have hx : Has g0 (8 * D.N + k * p.P) p.P (X k) := by
      intro t ht
      rw [hg0, altWiped, if_neg (by omega), g2 _ (by omega)]
      exact hX k hk t ht
    have hy : Has g0 (16 * D.N + k * p.P) p.P (Y k) := by
      intro t ht
      rw [hg0, altWiped, if_neg (by omega), g2 _ (by omega)]
      exact hY k hk t ht
    obtain ⟨g1', s1, b1, f1⟩ := altGrid (κ := κ) (u := u) r hk g0 (X k) (Y k) hx hy
      (fun c hc => by rw [hg0, altWiped, if_pos (by omega)]) (hshort k hk)
    obtain ⟨g2', s2, b2, f2⟩ := altAddGen (D := D) (κ := κ) (u := u) (E := bindVar e "fk" k)
      (sz := "fp") (n := p.P) (α := 36 * D.N) (β := 36 * D.N + p.P)
      (γ := 24 * D.N + k * p.P) (A := ix 36 [("fi",1)]) (B := extra 36 "fp" [("fi",1)])
      (C := atSlot 24 "fk") r'.k (by simp [Size.eval, r'.period])
      (fun i => by simp [ix, Index.eval, Size.eval, bindVar, r.n])
      (fun i => by simp [extra, Index.eval, Size.eval, bindVar, r.n, r.period])
      (fun i => by simp [atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring)
      (by omega) (by omega) (by omega) (by omega) (by omega) g1'
    refine ⟨g2', Steps.cons s0 (Steps.cons s1 s2), ⟨fun k' hk' t ht => ?_, fun c hc => ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · have := Nat.mul_le_mul_right p.P (show k' + 1 ≤ k by omega)
        rw [Nat.succ_mul] at this
        rw [f2 _ (by omega), f1 _ (by omega), hg0, altWiped, if_neg (by omega)]
        exact g1 k' hk' t ht
      · rw [b2 t ht, b1 t (by omega), add_assoc, b1 (p.P + t) (by omega), cyclic]
    · rw [f2 c (by omega), f1 c (by omega), hg0, altWiped, if_neg (by omega), g2 c hc]
  obtain ⟨g, hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fk")
    (sz := "ft") (n := p.T) (I := I) (f := f) (by simp [Size.eval, r.count])
    ⟨fun k' h => absurd h (Nat.not_lt_zero _), Inside.refl _ _ _⟩ hstep
  exact ⟨g, by simpa [pointwise] using hs, fun k hk => h1 k hk, h2⟩


end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks


noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset

variable {D : Dims} {κ : ℕ} {u : Units} {e : Env} {p : Plan}

/-! ### The whole schedule -/

/-- **The schedule computes the scaled fold of the inverse transform.** The rings are staged at
`56N` and `57N`. Only `[0, 56N)` and the zero cell `60N` change. -/
theorem altSchedule (r : Ready p D e) (f : Mem D) (x y : Vec (ZMod D.q))
    (hx : Has f (56 * D.N) D.N x) (hy : Has f (57 * D.N) D.N y)
    (hshort : ∀ i < D.N, zabs (x i) ≤ 16) :
    ∃ g, Steps D κ u e (schedule u) f g ∧
      Has g (52 * D.N) D.N (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) *
        fold3 D.N (spread p (result p x y)) i) ∧
      ∀ c, 56 * D.N ≤ c → c ≠ 60 * D.N → g c = f c := by
  have hlim := r.reserve
  have hN := D.N_pos
  have h8 := r.area
  have hW := r.width
  -- the persistent zero
  have e60 : (ix 60).eval κ e = 60 * D.N := by simp [ix, Index.eval, Size.eval, r.n]
  have s0 := Steps.cell (D := D) (κ := κ) (u := u) (a := .sub) (f := f)
    r.k e60 (by omega) e60 (by omega) e60 (by omega) (by intro h; cases h)
  set f0 := Function.update f (60 * D.N) (calcAt D .sub (f (60 * D.N)) (f (60 * D.N))) with hf0
  have f0z : f0 (60 * D.N) = 0 := by rw [hf0, Function.update_self, calcAt, sub_self]
  have f0e : ∀ c, c ≠ 60 * D.N → f0 c = f c := fun c hc => Function.update_of_ne hc _ _
  -- the first forward transform
  obtain ⟨f1, s1, g1, i1⟩ := altLoad (κ := κ) (u := u) r (Or.inl rfl) f0 x f0z
    (fun i hi => by rw [f0e _ (by omega)]; exact hx i hi)
  obtain ⟨f2, s2, g2, i2⟩ := altPass (κ := κ) (u := u) r false (src := 0) (dst := 8)
    (by omega) (by omega) rfl rfl (by omega) f1 (chunk p x) (by simpa using g1)
    (by rw [i1 _ (by omega), f0z])
  -- the second forward transform
  obtain ⟨f3, s3, g3, i3⟩ := altLoad (κ := κ) (u := u) r (Or.inr rfl) f2 y
    (by rw [i2 _ (by omega) (by omega), i1 _ (by omega), f0z])
    (fun i hi => by rw [i2 _ (by omega) (by omega), i1 _ (by omega), f0e _ (by omega)];
                    exact hy i hi)
  obtain ⟨f4, s4, g4, i4⟩ := altPass (κ := κ) (u := u) r false (src := 0) (dst := 16)
    (by omega) (by omega) rfl rfl (by omega) f3 (chunk p y) (by simpa using g3)
    (by rw [i3 _ (by omega), i2 _ (by omega) (by omega), i1 _ (by omega), f0z])
  -- the pointwise products
  have gx : GridHas p f4 (8 * D.N) (trans p false (chunk p x)) := by
    intro k hk t ht
    have := altSlot_bound r hk ht
    rw [i4 _ (by omega) (by omega), i3 _ (by omega)]
    exact g2 k hk t ht
  have hsx : ∀ k < p.T, ∀ i < p.P, zabs (trans p false (chunk p x) k i) ≤ D.K := by
    intro k _ i _
    refine (altTrans_bound p x (c := 16) (fun i hi => hshort i (by rw [r.size]; exact hi))
      false k i).trans r.short
  obtain ⟨f5, s5, g5, i5⟩ := altPointwise (κ := κ) (u := u) r f4 _ _ gx g4 hsx
  -- the inverse transform
  obtain ⟨f6, s6, g6, i6⟩ := altPass (κ := κ) (u := u) r true (src := 24) (dst := 8)
    (by omega) (by omega) rfl rfl (by omega) f5 (freq p x y) g5
    (by rw [i5 _ (by omega), i4 _ (by omega) (by omega), i3 _ (by omega),
      i2 _ (by omega) (by omega), i1 _ (by omega), f0z])
  -- scatter, fold and normalise
  have s7 := altWipe (D := D) (κ := κ) (u := u) (e := e) (b := 52) (sz := .mul 3 "N")
    (n := 3 * D.N) r.k r.n (by simp [Size.eval, r.n]) (by omega) f6
  set f7 := altWiped f6 (52 * D.N) (3 * D.N) with hf7
  have g7 : GridHas p f7 (8 * D.N) (result p x y) := by
    intro k hk t ht
    have := altSlot_bound r hk ht
    rw [hf7, altWiped, if_neg (by omega)]
    exact g6 k hk t ht
  obtain ⟨f8, s8, g8, i8⟩ := altScatter (κ := κ) (u := u) r f7 _ g7
    (fun c hc => by rw [hf7, altWiped, if_pos (by omega)])
  obtain ⟨f9, s9, g9, i9⟩ := altReduce3 (κ := κ) (u := u) r f8 _ g8
  obtain ⟨f10, s10, g10, i10⟩ := altNormalizeSteps (κ := κ) (u := u) r f9 _ g9
  refine ⟨f10, ?_, g10, fun c hc hc60 => ?_⟩
  · unfold schedule
    exact Steps.append (Steps.append (Steps.append (Steps.append s0 s1) s2) s3)
      (Steps.cons s4 (Steps.cons s5 (Steps.cons s6 (Steps.cons s7 (Steps.cons s8
        (Steps.cons s9 s10))))))
  · rw [i10 c (by omega), i9 c (by omega) (by omega), i8 c (by omega) (by omega), hf7, altWiped,
      if_neg (by omega), i6 c (by omega) (by omega), i5 c (by omega), i4 c (by omega) (by omega),
      i3 c (by omega), i2 c (by omega) (by omega), i1 c (by omega), f0e c hc60]


/-- **The block schedule multiplies two ring elements.** For a short first factor staged at `56N`
and any second factor at `57N`, the schedule leaves the coefficients of the negacyclic product at
`52N`. Only `[0, 56N)` and the zero cell `60N` change. -/
theorem altSchedule_ring (r : Ready p D e) (f : Mem D) (x y : Rg D)
    (hx : Has f (56 * D.N) D.N (Schoolbook.coeff x)) (hy : Has f (57 * D.N) D.N (Schoolbook.coeff y))
    (hshort : cnorm x ≤ 16) :
    ∃ g, Steps D κ u e (schedule u) f g ∧ Has g (52 * D.N) D.N (Schoolbook.coeff (x * y)) ∧
      ∀ c, 56 * D.N ≤ c → c ≠ 60 * D.N → g c = f c := by
  obtain ⟨g, hs, hg, hf⟩ := altSchedule (κ := κ) (u := u) r f _ _ hx hy (fun i hi => by
    rw [Schoolbook.coeff, dif_pos hi]
    exact (zabs_coeffs_le_cnorm _ _).trans hshort)
  exact ⟨g, hs, fun i hi => (hg i hi).trans (altRoute_coeff p D r.size x y hi), hf⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks


noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset

/-! ## Lowering `Steps` to the execution of the encryption circuit on `x1` -/

/-- A scalar operation on two `K`-bit words computing `c` whenever `ok` holds of its first input. -/
def altGood (D : Dims) (o : Op) (c : ZMod D.q → ZMod D.q → ZMod D.q) (ok : ZMod D.q → Prop) :
    Prop :=
  ∃ p0 p1 : Port, o.component.inputs = [p0, p1] ∧ o.component.outputs.length = 1 ∧
    p0.count.eval 0 (o.component.env [D.K]) = 1 ∧ p0.width.eval 0 (o.component.env [D.K]) = D.K ∧
    p1.count.eval 0 (o.component.env [D.K]) = 1 ∧ p1.width.eval 0 (o.component.env [D.K]) = D.K ∧
    (∀ xs, o.component.require [D.K] xs = true) ∧ o.component.randAt [D.K] = 0 ∧
    ∀ x y, ok x → ∀ cs, o.component.meaning [D.K] [Schoolbook.word D x, Schoolbook.word D y] cs =
      [Schoolbook.word D (c x y)]

theorem altGood_add (D : Dims) :
    altGood D ⟨WordAdd, WordAdd.tm⟩ (fun x y => x + y) (fun _ => True) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl,
    fun x y _ cs => Schoolbook.scalar_add x y cs⟩

theorem altGood_sub (D : Dims) :
    altGood D ⟨WordSub, WordSub.tm⟩ (fun x y => x - y) (fun _ => True) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl,
    fun x y _ cs => Schoolbook.scalar_sub x y cs⟩

/-- The two units that `Steps` leaves abstract. -/
def altUnitsGood (D : Dims) (u : Units) : Prop :=
  altGood D u.mul (fun x y => x * y) (fun x => zabs x ≤ D.K) ∧
    altGood D u.half (fun x _ => (2 : ZMod D.q) ^ (D.K - 1) * x) (fun _ => True)

theorem altUnits_op {D : Dims} {u : Units} (hu : altUnitsGood D u) (a : Action) :
    altGood D (op u a) (calcAt D a) (fun x => a = .mul → zabs x ≤ D.K) := by
  cases a
  · obtain ⟨p0, p1, h⟩ := altGood_add D
    exact ⟨p0, p1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, fun x y _ cs => h.2.2.2.2.2.2.2.2 x y trivial cs⟩
  · obtain ⟨p0, p1, h⟩ := altGood_sub D
    exact ⟨p0, p1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, fun x y _ cs => h.2.2.2.2.2.2.2.2 x y trivial cs⟩
  · obtain ⟨p0, p1, h⟩ := hu.1
    exact ⟨p0, p1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, fun x y hx cs => h.2.2.2.2.2.2.2.2 x y (hx rfl) cs⟩
  · obtain ⟨p0, p1, h⟩ := hu.2
    exact ⟨p0, p1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, fun x y _ cs => h.2.2.2.2.2.2.2.2 x y trivial cs⟩

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {S : ℕ} {H : Handler m}

theorem altRunBody (κ : ℕ) (ns : List Node) (env : String → ℕ) (s : Store) :
    (Node.run (explutCircuit S) κ H (bodyNode ns) env s : m Store) =
      Node.runAll (explutCircuit S) κ H ns env s := by
  match ns with
  | [] => simp [bodyNode, Node.run_seq]
  | [n] => simp [bodyNode, Node.runAll_cons, Node.runAll_nil]
  | _ :: _ :: _ => simp [bodyNode, Node.run_seq]

theorem altLimit (D : Dims) (κ : ℕ) : limit D = RB.x1.len D κ * D.N := by
  simp only [limit, RB.len, C2]

/-- **Lowering.** Every `Steps` derivation runs in the encryption circuit. It changes only `x1`,
as described, and every buffer that is not a ring buffer is unchanged. -/
theorem altLower {D : Dims} {κ : ℕ} {u : Units} (hH0 : H.coins 0 = pure [])
    (hu : altUnitsGood D u) {env : Env} {ns : List Node} {f g : Mem D}
    (h : Steps D κ u env ns f g) :
    ∀ (s : Store) (σ : RB → ℕ → Rg D), Rep D κ s (Function.update σ .x1 (Schoolbook.pack D f)) →
      ∃ s', (Node.runAll (explutCircuit S) κ H ns env s : m Store) = pure s' ∧
        Rep D κ s' (Function.update σ .x1 (Schoolbook.pack D g)) ∧
        ∀ x, (∀ b : RB, b.name ≠ x) → s'.lookup x = s.lookup x := by
  induction h with
  | nil => intro s σ hr; exact ⟨s, Node.runAll_nil .., hr, fun _ _ => rfl⟩
  | @cell e a i j r x y z f hk hi hx hj hy hr hz hshort =>
    intro s σ hrep
    obtain ⟨p0, p1, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := altUnits_op hu a
    have hp : pvOf κ e ["K"] = [D.K] := by simp [pvOf, Size.eval, hk]
    have hl := altLimit D κ
    have o := Schoolbook.out_scalar (S := S) (H := H) (a := .x1) (b := .x1) (dst := .x1)
      (op := op u a) (ps := ["K"]) (z := calcAt D a (f x) (f y)) (p0 := p0) (p1 := p1)
      hH0 hrep hk hi (hl ▸ hx) hj (hl ▸ hy) hr (hl ▸ hz) h1 h2
      (by rw [hp]; exact h3) (by rw [hp]; exact h4) (by rw [hp]; exact h5) (by rw [hp]; exact h6)
      (by rw [hp]; exact h7) (by rw [hp]; exact h8)
      (by intro cs; rw [hp, Function.update_self, Schoolbook.flat_pack]; exact h9 _ _ hshort cs)
    refine ex_out o fun s' hr' hl' => ex_nil ⟨?_, hl'⟩
    rw [Function.update_self, Schoolbook.flat_pack, Function.update_idem] at hr'
    exact hr'
  | append ha hb iha ihb =>
    intro s σ hr
    obtain ⟨s1, e1, r1, l1⟩ := iha s σ hr
    obtain ⟨s2, e2, r2, l2⟩ := ihb s1 σ r1
    refine ⟨s2, ?_, r2, fun x hx => (l2 x hx).trans (l1 x hx)⟩
    rw [Node.runAll_append, e1, LawfulFailure.pure_eq, pure_bind, e2]
  | @loop e i sz ns n v hn step ih =>
    intro s σ hr
    obtain ⟨s', e', r', l'⟩ := ex_loop (S := S) (H := H) (κ := κ) (i := i) (sz := sz)
      (body := bodyNode ns) (env := e)
      (I := fun k t => Rep D κ t (Function.update σ .x1 (Schoolbook.pack D (v k))) ∧
        ∀ x, (∀ b : RB, b.name ≠ x) → t.lookup x = s.lookup x) ⟨hr, fun _ _ => rfl⟩
      (fun k hk t ⟨ht, hl⟩ => by
        rw [hn] at hk
        obtain ⟨t', et, rt, lt⟩ := ih k hk t σ ht
        exact ⟨t', by rw [altRunBody]; exact et, rt, fun x hx => (lt x hx).trans (hl x hx)⟩)
    rw [hn] at r'
    refine ⟨s', ?_, r', l'⟩
    rw [repeatNode, Node.runAll_cons, e', LawfulFailure.pure_eq, pure_bind, Node.runAll_nil]
    exact LawfulFailure.pure_eq s'

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks


noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {S : ℕ} {H : Handler m}

/-- **The block product runs in the encryption circuit.** Given multiplication and halving units, the
schedule leaves the coefficients of `x * y` at `52N` of `x1`. All other ring buffers are unchanged,
as are the inputs at `56N` and `57N` and every non-ring buffer. -/
theorem altSchedule_run {D : Dims} {κ : ℕ} {u : Units} {e : Env} {p : Plan}
    (hH0 : H.coins 0 = pure []) (hu : altUnitsGood D u) (r : Ready p D e) (f : Mem D)
    (x y : Rg D) (hx : Has f (56 * D.N) D.N (Schoolbook.coeff x))
    (hy : Has f (57 * D.N) D.N (Schoolbook.coeff y)) (hshort : cnorm x ≤ 16)
    (s : Store) (σ : RB → ℕ → Rg D) (hr : Rep D κ s (Function.update σ .x1 (Schoolbook.pack D f))) :
    ∃ s' g, (Node.runAll (explutCircuit S) κ H (schedule u) e s : m Store) = pure s' ∧
      Rep D κ s' (Function.update σ .x1 (Schoolbook.pack D g)) ∧
      Has g (52 * D.N) D.N (Schoolbook.coeff (x * y)) ∧
      (∀ c, 56 * D.N ≤ c → c ≠ 60 * D.N → g c = f c) ∧
      ∀ z, (∀ b : RB, b.name ≠ z) → s'.lookup z = s.lookup z := by
  obtain ⟨g, hs, hg, hf⟩ := altSchedule_ring (κ := κ) (u := u) r f x y hx hy hshort
  obtain ⟨s', e', r', l'⟩ := altLower (S := S) (H := H) hH0 hu hs s σ hr
  exact ⟨s', g, e', r', hg, hf, l'⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks


noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {S : ℕ} {H : Handler m}

/-! ## A drop-in replacement for `Schoolbook.columns true` -/

/-- Each column stages the short ring `bx[0]` at `x1[56]` and the public ring at `x1[57]`. It runs
the block schedule, copies `x1[52]` to `bo[col]` and adds the paired public ring. -/
def altBlockCols (u : Units) (sz : Size) (bx bo : RB) (i j : Index) : Node :=
  .loop "col" sz (.seq (([.copy ⟨RB.x1.name, ix 56⟩ ⟨bx.name, ⟨0, []⟩⟩ "N",
      .copy ⟨RB.x1.name, ix 57⟩ ⟨RB.mpk.name, i⟩ "N"] ++ schedule u) ++
    [.copy ⟨bo.name, ⟨0, [("col", "N")]⟩⟩ ⟨RB.x1.name, ix 52⟩ "N",
     Schoolbook.CoeffZip.ringNode false bo .mpk bo ⟨0, [("col", "N")]⟩ j ⟨0, [("col", "N")]⟩]))

theorem altPack_of_has {D : Dims} {g : Mem D} {b : ℕ} {z : Rg D}
    (h : Has g (b * D.N) D.N (Schoolbook.coeff z)) : Schoolbook.pack D g b = z := by
  apply Negacyclic.ext
  funext i
  rw [Schoolbook.pack, Negacyclic.coeffs_ofCoeffs, h i i.isLt, Schoolbook.coeff, dif_pos i.isLt]

set_option maxHeartbeats 1600000 in
theorem altOut_blockCols {D : Dims} {κ : ℕ} {u : Units} {p : Plan} {env : String → ℕ}
    {s : Store} {σ : RB → ℕ → Rg D} {sz : Size} {n o : ℕ} {bx bo : RB} {i j : Index}
    (hH0 : H.coins 0 = pure []) (hu : altUnitsGood D u)
    (hready : ∀ c, Ready p D (bindVar env "col" c))
    (x mp : ℕ → Rg D) (hsx : cnorm (x 0) ≤ 16) (hr : Rep D κ s σ)
    (hn : sz.eval κ env = n) (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hi : ∀ c, i.eval κ (bindVar env "col" c) = (o + c) * D.N)
    (hj : ∀ c u, j.eval κ (bindVar (bindVar env "col" c) "zi" u) = (o + (n + c)) * D.N)
    (hb : o + 2 * n ≤ RB.mpk.len D κ) (ho : n ≤ bo.len D κ)
    (hl : 1 ≤ bx.len D κ) (hxb : bx ≠ bo) (hmb : RB.mpk ≠ bo)
    (hxs : bx ≠ .x1) (hos : bo ≠ .x1)
    (hx : σ bx 0 = x 0) (h1 : x 1 = 1) (hm : σ .mpk = mp) :
    ∃ w, Out D κ S H (altBlockCols u sz bx bo i j) env s
      (Function.update (Function.update σ .x1 w) bo (upd (σ bo) 0 n (vecMatF D mp 2 n x o))) := by
  let g := vecMatF D mp 2 n x o
  let state := fun c w => Function.update (Function.update σ .x1 w) bo (upd (σ bo) 0 c g)
  let I := fun c t => ∃ w, Rep D κ t (state c w) ∧
    ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have init : I 0 s := by
    have e : state 0 (σ .x1) = σ := by
      funext b r
      by_cases h : b = bo
      · subst b; simp [state, upd]
      · simp [state, h]
    exact ⟨σ .x1, by rw [e]; exact hr, fun _ _ => rfl⟩
  unfold altBlockCols
  generalize he : Node.seq _ = body
  suffices step : ∀ c < sz.eval κ env, ∀ t, I c t →
      ∃ t', (Node.run (explutCircuit S) κ H body (bindVar env "col" c) t : m Store) =
        pure t' ∧ I (c + 1) t' by
    obtain ⟨s', heq, hs⟩ := ex_loop init step
    rw [hn] at hs
    obtain ⟨w, hw⟩ := hs
    exact ⟨w, s', heq, hw⟩
  subst body
  intro c hc t ⟨w, ht, hlk⟩
  rw [hn] at hc
  have r := hready c
  have hN' := r.n
  have hK' := r.k
  have hlim := r.reserve
  have hx1 : 64 ≤ RB.x1.len D κ := by
    have := altLimit D κ
    rw [this] at hlim
    exact Nat.le_of_mul_le_mul_right hlim D.N_pos
  set E := bindVar env "col" c with hE
  -- stage both inputs
  have c1 := out_copy (S := S) (H := H) (c := "N") (n := 1) (b0 := bx) (bo := .x1) (o0 := 0)
    (oo := 56) (i0 := ⟨0, []⟩) (io := ix 56) (fun _ => x 0) ht
    (by simp [Size.eval, hN']) hK' (by simp [Index.eval, Size.eval]) (by omega)
    (by simp [ix, Index.eval, Size.eval, hN']) (by omega)
    (fun r hr => by
      have : r = 0 := by omega
      subst this
      simp [state, hxb, hxs, hx])
  obtain ⟨s1, e1, r1, l1⟩ := c1
  set σ1 := Function.update (state c w) .x1 (upd (state c w .x1) 56 1 (fun _ => x 0)) with hσ1
  have c2 := out_copy (S := S) (H := H) (c := "N") (n := 1) (b0 := .mpk) (bo := .x1)
    (o0 := o + c) (oo := 57) (i0 := i) (io := ix 57) (fun _ => mp (o + c)) r1
    (by simp [Size.eval, hN']) hK' (hi c) (by omega)
    (by simp [ix, Index.eval, Size.eval, hN']) (by omega)
    (fun r hr => by
      have : r = 0 := by omega
      subst this
      simp [hσ1, state, hmb, hm])
  obtain ⟨s2, e2, r2, l2⟩ := c2
  set σ2 := Function.update σ1 .x1 (upd (σ1 .x1) 57 1 (fun _ => mp (o + c))) with hσ2
  -- the block schedule
  set f := Schoolbook.flat D (σ2 .x1) with hf
  have hr2 : Rep D κ s2 (Function.update σ2 .x1 (Schoolbook.pack D f)) := by
    rw [hf, Schoolbook.pack_flat, Function.update_eq_self]; exact r2
  have hfx : Has f (56 * D.N) D.N (Schoolbook.coeff (x 0)) := by
    intro t ht'
    rw [hf, Schoolbook.flat_at _ _ ht']
    simp [hσ2, hσ1, upd]
  have hfy : Has f (57 * D.N) D.N (Schoolbook.coeff (mp (o + c))) := by
    intro t ht'
    rw [hf, Schoolbook.flat_at _ _ ht']
    simp [hσ2, upd]
  obtain ⟨s3, g3, e3, r3, h3, -, l3⟩ := altSchedule_run (S := S) (H := H) hH0 hu r f (x 0)
    (mp (o + c)) hfx hfy hsx s2 σ2 hr2
  -- copy out and add the pair
  have hcopy : Schoolbook.pack D g3 52 = x 0 * mp (o + c) := altPack_of_has h3
  set σ3 := Function.update σ2 .x1 (Schoolbook.pack D g3) with hσ3
  have c4 := out_copy (S := S) (H := H) (c := "N") (n := 1) (b0 := .x1) (bo := bo)
    (o0 := 52) (oo := c) (i0 := ix 52) (io := ⟨0, [("col", "N")]⟩) (fun _ => x 0 * mp (o + c)) r3
    (by simp [Size.eval, hN']) hK' (by simp [ix, Index.eval, Size.eval, hN']) (by omega)
    (by simp [hE, Index.eval, Size.eval, bindVar, hN]; ring) (by omega)
    (fun r hr => by
      have : r = 0 := by omega
      subst this
      simp [hσ3, hcopy])
  obtain ⟨s4, e4, r4, l4⟩ := c4
  have hcol : ∀ u, (⟨0, [("col", "N")]⟩ : Index).eval κ (bindVar E "zi" u) = c * D.N := by
    intro u; simp [hE, Index.eval, Size.eval, bindVar, hN, Nat.mul_comm]
  have c5 := Schoolbook.CoeffZip.out_ring (S := S) (H := H) false (a := bo) (b := .mpk) (dst := bo)
    (p := c) (q := o + (n + c)) (r := c) hH0 (x 0 * mp (o + c)) (mp (o + (n + c))) r4
    (by simp [hE, bindVar, hN]) hK' hcol (by omega) (hj c) (by omega) hcol (by omega)
    (by simp [upd])
    (by simp [hσ3, hσ2, hσ1, state, hmb, hm])
  obtain ⟨s5, e5, r5, l5⟩ := c5
  refine ⟨s5, ?_, ?_⟩
  · simp only [Node.run_seq, Node.runAll_append, Node.runAll_cons, Node.runAll_nil, e1, e2, e3,
      e4, e5, LawfulFailure.pure_eq, pure_bind]
  · refine ⟨Schoolbook.pack D g3, ?_, fun a ha => ?_⟩
    · have hv : x 0 * mp (o + c) + mp (o + (n + c)) = g c := by
        simp [g, vecMatF, Finset.sum_range_succ, h1]
      have hupd : upd (upd (upd (σ bo) 0 c g) c 1 (fun _ => x 0 * mp (o + c))) c 1
          (fun _ => Schoolbook.CoeffZip.combine false (x 0 * mp (o + c)) (mp (o + (n + c)))) =
          upd (σ bo) 0 (c + 1) g := by
        funext r'
        simp only [upd, Schoolbook.CoeffZip.combine, Bool.false_eq_true, ite_false]
        rcases lt_trichotomy r' c with h | rfl | h
        · rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩,
            if_pos ⟨by omega, by omega⟩]
        · rw [if_pos ⟨le_rfl, by omega⟩, if_pos ⟨by omega, by omega⟩, Nat.sub_zero, hv]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have e3 : σ3 bo = upd (σ bo) 0 c g := by
        simp [hσ3, hσ2, hσ1, state, Function.update_of_ne hos]
      convert r5 using 1
      funext b r'
      by_cases hb' : b = bo
      · subst hb'
        rw [Function.update_self, Function.update_self, e3, hupd]
        simp [state]
      · rw [Function.update_of_ne hb', Function.update_of_ne hb']
        by_cases hx1' : b = .x1
        · subst hx1'
          simp [state, hσ3, Function.update_of_ne hos.symm]
        · simp [state, hσ3, hσ2, hσ1, hb', hx1']
    · rw [l5 a ha, l4 a ha, l3 a ha, l2 a ha, l1 a ha, hlk a ha]


/-- `Ready` for the compact plan, given the circuit sizes `fb fm fa fp ft fs flg` in the environment. -/
theorem altReady (S κ : ℕ) (e : Env) (hk : e "K" = (dims S κ).K) (hn : e "N" = (dims S κ).N)
    (hb : e "fb" = (altPlan S κ).B) (hm : e "fm" = (altPlan S κ).m)
    (ha : e "fa" = (altPlan S κ).M) (hp : e "fp" = (altPlan S κ).P)
    (ht : e "ft" = (altPlan S κ).T) (hs : e "fs" = (altPlan S κ).step)
    (hl : e "flg" = (altPlan S κ).l + 1) : Ready (altPlan S κ) (dims S κ) e :=
  ⟨altPlan_size S κ, altPlan_reserve S κ, altPlan_short S κ, hk, hn, hb, hm, ha, hp, ht, hs, hl⟩


/-- The interface `altGood` is met by the existing short multiplier for multipliers of size 16. -/
theorem altGood_short (D : Dims) :
    altGood D ⟨ShortMul, ShortMul.tm⟩ (fun x y => x * y) (fun x => zabs x ≤ 16) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl,
    fun x y hx cs => Schoolbook.scalar_mul x y hx cs⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
