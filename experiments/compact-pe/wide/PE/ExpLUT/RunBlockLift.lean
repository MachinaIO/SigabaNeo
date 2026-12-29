import PE.ExpLUT.RunBlockLayout

/-!
# Lifting block products, transform bounds and the compact plan

* `lift_block_product`: if every inverse transform output `v s` (`s < T`) has the
  auxiliary view `Σ_{i+j=s} T · view(chunk x i) · view(chunk y j)`, then the signed
  fold of the scattered differences is `T · x · y` in the full negacyclic ring.
  Block polynomials have degree `< m` and `2m = M`, so the products need no wrap.
* `trans_chunk_zabs`: forward transforms of a 16-short ring stay `16 T`-short.
* `compactPlan`: the plan `l = ⌈log₂(κ+1)⌉`, `d = 2^(b+1+⌈log₂(l+1)⌉)` with
  `N = B m`, `16 T ≤ K`, `64 N ≤ limit`, and `(2^(K-1))^(l+1) · T = 1` modulo `q`.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset

section Lift
variable {R : Type*} [CommRing R]

theorem lift_collapse {A : Type*} [AddCommMonoid A] (S I J : Finset ℕ) (g : ℕ → ℕ → ℕ)
    (f : ℕ → ℕ → ℕ → A) (hg : ∀ i ∈ I, ∀ j ∈ J, g i j ∈ S) :
    ∑ s ∈ S, ∑ i ∈ I, ∑ j ∈ J, (if g i j = s then f s i j else 0) =
      ∑ i ∈ I, ∑ j ∈ J, f (g i j) i j := by
  rw [Finset.sum_comm (s := S) (t := I)]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm (s := S) (t := J)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_ite_eq, ite_eq_left (hg i hi j hj)]

theorem lift_sum_blocks {A : Type*} [AddCommMonoid A] (B m : ℕ) (f : ℕ → A) :
    ∑ k ∈ range (B * m), f k = ∑ i ∈ range B, ∑ a ∈ range m, f (i * m + a) := by
  induction B with
  | zero => simp
  | succ B ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The coefficient of one scaled monomial of exponent below the degree. -/
theorem lift_coeff_term {n : ℕ} (c : R) {e : ℕ} (he : e < n) (t : Fin n) :
    (c • (monoX n : Negacyclic R n) ^ e).coeffs t = if e = t then c else 0 := by
  rw [LutMath.coeffs_smul_monoX_pow, LutMath.ind, Nat.mod_eq_of_lt (by omega : e < 2 * n),
    ite_eq_right (by omega : e ≠ (t : ℕ) + n)]
  split_ifs <;> simp

/-- The auxiliary view has the low-high difference as its coefficient. -/
theorem lift_view_coeffs (p : Plan) (x : Vec R) {t : ℕ} (ht : t < p.M) :
    (view p x).coeffs ⟨t, ht⟩ = diff p x t := by
  have hP : p.P = p.M + p.M := by rw [Plan.P]; ring
  rw [view, embed, Negacyclic.coeffs_sum, Finset.sum_apply, hP, sum_range_add]
  have h1 : ∀ i ∈ range p.M, (x i • (monoX p.M : Negacyclic R p.M) ^ i).coeffs ⟨t, ht⟩ =
      if i = t then x i else 0 := fun i hi => lift_coeff_term _ (mem_range.1 hi) _
  have h2 : ∀ i ∈ range p.M,
      (x (p.M + i) • (monoX p.M : Negacyclic R p.M) ^ (p.M + i)).coeffs ⟨t, ht⟩ =
        -(if i = t then x (p.M + i) else 0) := by
    intro i hi
    rw [pow_add, monoX_pow_n, neg_one_mul, smul_neg, Negacyclic.coeffs_neg, Pi.neg_apply,
      lift_coeff_term _ (mem_range.1 hi)]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_neg_distrib, sum_ite_eq', sum_ite_eq',
    ite_eq_left (mem_range.2 ht), ite_eq_left (mem_range.2 ht), diff, sub_eq_add_neg]

/-- The polynomial of block `i` of `x` in degree `n`. -/
def liftBlock (p : Plan) (n : ℕ) (x : Vec R) (i : ℕ) : Negacyclic R n :=
  ∑ a ∈ range p.m, x (i * p.m + a) • (monoX n : Negacyclic R n) ^ a

theorem lift_view_chunk (p : Plan) (x : Vec R) {i : ℕ} (hi : i < p.B) :
    view p (chunk p x i) = liftBlock p p.M x i := by
  have hmP : p.m ≤ p.P := by unfold Plan.P Plan.M; omega
  rw [view, embed, liftBlock, ← sum_subset (range_mono hmP)
    (f := fun a => chunk p x i a • (monoX p.M : Negacyclic R p.M) ^ a)]
  · refine sum_congr rfl fun a ha => ?_
    rw [chunk, ite_eq_left ⟨hi, mem_range.1 ha⟩]
  · intro a _ ha
    rw [chunk, ite_eq_right (fun h => ha (mem_range.2 h.2)), zero_smul]

theorem lift_block_mul (p : Plan) (n : ℕ) (c : R) (x y : Vec R) (i j : ℕ) :
    algebraMap R (Negacyclic R n) c * liftBlock p n x i * liftBlock p n y j =
      ∑ a ∈ range p.m, ∑ b ∈ range p.m,
        (c * x (i * p.m + a) * y (j * p.m + b)) • (monoX n : Negacyclic R n) ^ (a + b) := by
  rw [liftBlock, liftBlock, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [Algebra.smul_def, map_mul, pow_add]
  ring

theorem lift_block_coeffs (p : Plan) (c : R) (x y : Vec R) (i j : ℕ) {t : ℕ} (ht : t < p.M) :
    (algebraMap R (Negacyclic R p.M) c * liftBlock p p.M x i * liftBlock p p.M y j).coeffs
        ⟨t, ht⟩ =
      ∑ a ∈ range p.m, ∑ b ∈ range p.m,
        if a + b = t then c * x (i * p.m + a) * y (j * p.m + b) else 0 := by
  rw [lift_block_mul, Negacyclic.coeffs_sum, Finset.sum_apply]
  refine sum_congr rfl fun a ha => ?_
  rw [Negacyclic.coeffs_sum, Finset.sum_apply]
  refine sum_congr rfl fun b hb => ?_
  have : a + b < p.M := by
    have := mem_range.1 ha; have := mem_range.1 hb; unfold Plan.M; omega
  exact lift_coeff_term _ this _

/-- One block product lifted from degree `M` to an arbitrary degree, without wrap. -/
theorem lift_block_lift (p : Plan) (n : ℕ) (c : R) (x y : Vec R) (i j : ℕ) :
    ∑ t ∈ range p.M, (∑ a ∈ range p.m, ∑ b ∈ range p.m,
        if a + b = t then c * x (i * p.m + a) * y (j * p.m + b) else 0) •
          (monoX n : Negacyclic R n) ^ t =
      algebraMap R (Negacyclic R n) c * liftBlock p n x i * liftBlock p n y j := by
  rw [lift_block_mul]
  simp only [sum_smul, ite_smul, zero_smul]
  exact lift_collapse _ _ _ (fun a b => a + b)
    (fun t a b => (c * x (i * p.m + a) * y (j * p.m + b)) • (monoX n : Negacyclic R n) ^ t)
    (fun a ha b hb => by simp only [mem_range] at *; unfold Plan.M; omega)

theorem lift_embed_fold3 (n : ℕ) (w : Vec R) :
    embed n n (fold3 n w) = embed n (3 * n) w := by
  have h3 : 3 * n = n + n + n := by ring
  simp only [embed, fold3]
  rw [h3, sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [pow_add, monoX_pow_n, Algebra.smul_def, map_sub, map_add, two_mul]
  ring

theorem lift_embed_spread (p : Plan) (v : ℕ → Vec R) (n w : ℕ)
    (hw : ∀ s < p.T, ∀ t < p.M, s * p.m + t < w) :
    embed n w (spread p v) = ∑ s ∈ range p.T, ∑ t ∈ range p.M,
      diff p (v s) t • (monoX n : Negacyclic R n) ^ (s * p.m + t) := by
  simp only [embed, spread, sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm (s := range w) (t := range p.T)]
  refine sum_congr rfl fun s hs => ?_
  rw [Finset.sum_comm (s := range w) (t := range p.M)]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_ite_eq, ite_eq_left (mem_range.2 (hw s (mem_range.1 hs) t (mem_range.1 ht)))]

theorem lift_embed_blocks (p : Plan) (x : Vec R) :
    embed (p.B * p.m) (p.B * p.m) x = ∑ i ∈ range p.B,
      (monoX (p.B * p.m) : Negacyclic R (p.B * p.m)) ^ (i * p.m) * liftBlock p (p.B * p.m) x i := by
  rw [embed, lift_sum_blocks]
  refine sum_congr rfl fun i _ => ?_
  rw [liftBlock, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_add, mul_smul_comm]

/-- **Lifting the block products to the full ring.** -/
theorem lift_block_product (p : Plan) (x y : Vec R) (v : ℕ → Vec R) {N : ℕ}
    (hN : N = p.B * p.m)
    (hv : ∀ s < p.T, view p (v s) = ∑ i ∈ range p.B, ∑ j ∈ range p.B,
      if i + j = s then (p.T : Negacyclic R p.M) * view p (chunk p x i) * view p (chunk p y j)
      else 0) :
    embed N N (fold3 N (spread p v)) =
      (p.T : Negacyclic R N) * embed N N x * embed N N y := by
  subst hN
  have hd : ∀ s < p.T, ∀ t (ht : t < p.M), diff p (v s) t = ∑ i ∈ range p.B, ∑ j ∈ range p.B,
      if i + j = s then (∑ a ∈ range p.m, ∑ b ∈ range p.m,
        if a + b = t then (p.T : R) * x (i * p.m + a) * y (j * p.m + b) else 0) else 0 := by
    intro s hs t ht
    rw [← lift_view_coeffs p (v s) ht, hv s hs, Negacyclic.coeffs_sum, Finset.sum_apply]
    refine sum_congr rfl fun i hi => ?_
    rw [Negacyclic.coeffs_sum, Finset.sum_apply]
    refine sum_congr rfl fun j hj => ?_
    split_ifs
    · rw [lift_view_chunk p x (mem_range.1 hi), lift_view_chunk p y (mem_range.1 hj),
        ← map_natCast (algebraMap R (Negacyclic R p.M)) p.T, lift_block_coeffs]
    · simp
  have hW : ∀ s < p.T, ∀ t < p.M, s * p.m + t < 3 * (p.B * p.m) := by
    intro s hs t ht
    have hB := p.B_pos
    have hs' : s + 1 ≤ 2 * p.B := by rw [Plan.T] at hs; omega
    have h1 : (s + 1) * p.m ≤ 2 * p.B * p.m := Nat.mul_le_mul_right _ hs'
    have h2 : p.m ≤ p.B * p.m := Nat.le_mul_of_pos_left _ hB
    rw [Plan.M] at ht
    nlinarith
  have hS : ∀ s ∈ range p.T, ∑ t ∈ range p.M,
      diff p (v s) t • (monoX (p.B * p.m) : Negacyclic R (p.B * p.m)) ^ (s * p.m + t) =
      ∑ i ∈ range p.B, ∑ j ∈ range p.B, if i + j = s then
        (monoX (p.B * p.m) : Negacyclic R (p.B * p.m)) ^ (s * p.m) *
          (algebraMap R (Negacyclic R (p.B * p.m)) (p.T : R) * liftBlock p (p.B * p.m) x i *
            liftBlock p (p.B * p.m) y j) else 0 := by
    intro s hs
    have e1 : ∑ t ∈ range p.M,
        diff p (v s) t • (monoX (p.B * p.m) : Negacyclic R (p.B * p.m)) ^ (s * p.m + t) =
        (monoX (p.B * p.m) : Negacyclic R (p.B * p.m)) ^ (s * p.m) * ∑ t ∈ range p.M,
          diff p (v s) t • (monoX (p.B * p.m) : Negacyclic R (p.B * p.m)) ^ t := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [pow_add, mul_smul_comm]
    have e2 : ∑ t ∈ range p.M,
        diff p (v s) t • (monoX (p.B * p.m) : Negacyclic R (p.B * p.m)) ^ t =
        ∑ t ∈ range p.M, ∑ i ∈ range p.B, ∑ j ∈ range p.B,
          (if i + j = s then (∑ a ∈ range p.m, ∑ b ∈ range p.m,
            if a + b = t then (p.T : R) * x (i * p.m + a) * y (j * p.m + b) else 0) else 0) •
              (monoX (p.B * p.m) : Negacyclic R (p.B * p.m)) ^ t := by
      refine sum_congr rfl fun t ht => ?_
      rw [hd s (mem_range.1 hs) t (mem_range.1 ht), sum_smul]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_smul]
    rw [e1, e2, Finset.sum_comm (s := range p.M) (t := range p.B), Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := range p.M) (t := range p.B), Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [lift_block_lift]
    · simp
  have hC := lift_collapse (range p.T) (range p.B) (range p.B) (fun i j => i + j)
    (fun s i j => (monoX (p.B * p.m) : Negacyclic R (p.B * p.m)) ^ (s * p.m) *
      (algebraMap R (Negacyclic R (p.B * p.m)) (p.T : R) * liftBlock p (p.B * p.m) x i *
        liftBlock p (p.B * p.m) y j))
    (fun i hi j hj => by simp only [mem_range] at *; rw [Plan.T]; omega)
  rw [lift_embed_fold3, lift_embed_spread p v _ _ hW, sum_congr rfl hS, hC,
    lift_embed_blocks p x, lift_embed_blocks p y, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_natCast, add_mul, pow_add]
  ring

end Lift

/-! ### Coefficient bounds of the forward transforms -/

section Bound
variable {q : ℕ}

theorem chunk_zabs (p : Plan) {x : Vec (ZMod q)} {c : ℕ}
    (hx : ∀ i < p.B * p.m, zabs (x i) ≤ c) (j t : ℕ) : zabs (chunk p x j t) ≤ c := by
  unfold chunk
  split_ifs with h
  · apply hx
    have : (j + 1) * p.m ≤ p.B * p.m := Nat.mul_le_mul_right _ h.1
    rw [add_mul, one_mul] at this
    omega
  · rw [zabs_zero]; omega

theorem rotate_zabs (p : Plan) (inv : Bool) (k : ℕ) {y : Vec (ZMod q)} {c : ℕ}
    (hy : ∀ i, zabs (y i) ≤ c) (i : ℕ) : zabs (rotate p inv k y i) ≤ c := by
  unfold rotate
  split_ifs <;> exact hy _

theorem horner_zabs (p : Plan) (inv : Bool) {x : ℕ → Vec (ZMod q)} {c : ℕ}
    (hx : ∀ j i, zabs (x j i) ≤ c) (k : ℕ) : ∀ j i, zabs (horner p inv x k j i) ≤ j * c := by
  intro j
  induction j with
  | zero => intro i; simp [horner, zabs_zero]
  | succ j ih =>
    intro i
    show zabs (rotate p inv k (fun t => horner p inv x k j t + x j t) i) ≤ (j + 1) * c
    refine rotate_zabs p inv k (fun t => ?_) i
    calc zabs (horner p inv x k j t + x j t) ≤ zabs (horner p inv x k j t) + zabs (x j t) :=
          zabs_add_le _ _
      _ ≤ j * c + c := Nat.add_le_add (ih t) (hx j t)
      _ = (j + 1) * c := by ring

/-- Every forward or inverse transform of `c`-short inputs is `T c`-short. -/
theorem trans_zabs (p : Plan) (inv : Bool) {x : ℕ → Vec (ZMod q)} {c : ℕ}
    (hx : ∀ j i, zabs (x j i) ≤ c) (k i : ℕ) : zabs (trans p inv x k i) ≤ p.T * c :=
  horner_zabs p inv hx k p.T i

/-- **The forward transform of a 16-short ring is `16 T`-short**, at every position. -/
theorem trans_chunk_zabs (p : Plan) {x : Vec (ZMod q)}
    (hx : ∀ i < p.B * p.m, zabs (x i) ≤ 16) (k i : ℕ) :
    zabs (trans p false (chunk p x) k i) ≤ 16 * p.T := by
  rw [mul_comm]
  exact trans_zabs p false (fun j t => chunk_zabs p hx j t) k i

theorem trans_chunk_short {D : Dims} {e : Env} {p : Plan} (r : Ready p D e) {x : Mem D}
    (hx : ∀ i < D.N, zabs (x i) ≤ 16) (k i : ℕ) :
    zabs (trans p false (chunk p x) k i) ≤ D.K :=
  (trans_chunk_zabs p (fun i hi => hx i (r.size ▸ hi)) k i).trans r.short

end Bound

/-! ### The concrete plan of the compact dimensions -/

/-- `l = ⌈log₂(κ+1)⌉`, `d = 2^(b+1+⌈log₂(l+1)⌉)`. -/
def compactPlan (S κ : ℕ) : Plan where
  l := Nat.clog 2 (κ + 1)
  d := 2 ^ (addr S + 1 + Nat.clog 2 (Nat.clog 2 (κ + 1) + 1))
  hd := by positivity

theorem two_pow_clog_le (κ : ℕ) : 2 ^ Nat.clog 2 (κ + 1) ≤ 2 * (κ + 1) := by
  have hc : Nat.clog 2 (κ + 1) ≤ Nat.log 2 (κ + 1) + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) _).le
  calc 2 ^ Nat.clog 2 (κ + 1) ≤ 2 ^ (Nat.log 2 (κ + 1) + 1) :=
        Nat.pow_le_pow_right (by norm_num) hc
    _ = 2 * 2 ^ Nat.log 2 (κ + 1) := by rw [pow_succ]; ring
    _ ≤ 2 * (κ + 1) := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

theorem compact_size (S κ : ℕ) :
    (dims S κ).N = (compactPlan S κ).B * (compactPlan S κ).m := by
  show 2 ^ ringExp S κ = 2 ^ Nat.clog 2 (κ + 1) * (2 ^ Nat.clog 2 (κ + 1) *
    2 ^ (addr S + 1 + Nat.clog 2 (Nat.clog 2 (κ + 1) + 1)))
  rw [← pow_add, ← pow_add, ringExp]
  congr 1
  ring

theorem compact_short (S κ : ℕ) : 16 * (compactPlan S κ).T ≤ (dims S κ).K := by
  have h1 := two_pow_clog_le κ
  have h2 : (compactPlan S κ).T = 2 * 2 ^ Nat.clog 2 (κ + 1) := rfl
  have h3 : 16 * (κ + 1) ≤ unit S κ := Nat.mul_le_mul_right (κ + 1) (by omega)
  have h4 := unit_le_volume S κ
  show _ ≤ modBits S κ
  unfold modBits
  omega

theorem reserve_of_K {D : Dims} (h : 32 ≤ D.K) : 64 * D.N ≤ limit D :=
  Nat.mul_le_mul_right D.N (show 64 ≤ 2 * D.K by omega)

theorem compact_reserve (S κ : ℕ) : 64 * (dims S κ).N ≤ limit (dims S κ) := by
  apply reserve_of_K
  have := sixteen_le_volume S κ
  show 32 ≤ modBits S κ
  unfold modBits
  omega

theorem two_pow_K_eq_one (D : Dims) : (2 : ZMod D.q) ^ D.K = 1 := by
  have h : 2 ^ D.K = D.q + 1 := by
    have := Nat.one_le_two_pow (n := D.K)
    simp only [Dims.q]
    omega
  have h' : ((2 ^ D.K : ℕ) : ZMod D.q) = ((D.q : ℕ) : ZMod D.q) + 1 := by
    rw [h, Nat.cast_add, Nat.cast_one]
  rw [ZMod.natCast_self, zero_add, Nat.cast_pow, Nat.cast_ofNat] at h'
  exact h'

/-- **Normalization**: `l + 1` halvings cancel the factor `T = 2^(l+1)` modulo the odd `q`. -/
theorem half_pow_mul_T (D : Dims) (p : Plan) :
    ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) * (p.T : ZMod D.q) = 1 := by
  rw [p.T_eq, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ← pow_succ,
    Nat.sub_add_cancel D.K_pos, two_pow_K_eq_one, one_pow]

/-- Normalizing a `T`-scaled ring by `l + 1` halvings recovers the ring. -/
theorem half_pow_smul_T (D : Dims) (p : Plan) (z : Rg D) :
    ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) • ((p.T : Rg D) * z) = z := by
  rw [← map_natCast (algebraMap (ZMod D.q) (Rg D)) p.T, Algebra.smul_def, ← mul_assoc,
    ← map_mul, half_pow_mul_T, map_one, one_mul]

/-- The compact plan satisfies every dimension field of `Ready`. -/
theorem compact_ready (S κ : ℕ) {e : Env}
    (hk : e "K" = (dims S κ).K) (hn : e "N" = (dims S κ).N)
    (hb : e "fb" = (compactPlan S κ).B) (hm : e "fm" = (compactPlan S κ).m)
    (ha : e "fa" = (compactPlan S κ).M) (hp : e "fp" = (compactPlan S κ).P)
    (ht : e "ft" = (compactPlan S κ).T) (hs : e "fs" = (compactPlan S κ).step)
    (hl : e "flg" = (compactPlan S κ).l + 1) :
    Ready (compactPlan S κ) (dims S κ) e :=
  ⟨compact_size S κ, compact_reserve S κ, compact_short S κ, hk, hn, hb, hm, ha, hp, ht, hs, hl⟩

/-! ### The normalized product and its coefficients -/

section Final
variable {R : Type*} [CommRing R]

theorem embed_coeffs {n : ℕ} (w : Vec R) {i : ℕ} (hi : i < n) :
    (embed n n w).coeffs ⟨i, hi⟩ = w i := by
  rw [embed, Negacyclic.coeffs_sum, Finset.sum_apply,
    sum_congr rfl (fun k hk => lift_coeff_term (w k) (mem_range.1 hk) ⟨i, hi⟩), sum_ite_eq',
    ite_eq_left (mem_range.2 hi)]

theorem embed_smul {n w : ℕ} (c : R) (x : Vec R) :
    embed n w (fun i => c * x i) = c • embed n w x := by
  rw [embed, embed, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul]

theorem chunk_congr (p : Plan) {x x' : Vec R} (h : ∀ i < p.B * p.m, x i = x' i) :
    chunk p x = chunk p x' := by
  funext j t
  unfold chunk
  split_ifs with hc
  · apply h
    have : (j + 1) * p.m ≤ p.B * p.m := Nat.mul_le_mul_right _ hc.1
    rw [add_mul, one_mul] at this
    omega
  · rfl

theorem embed_schoolbook {D : Dims} (a : Rg D) : embed D.N D.N (Schoolbook.coeff a) = a := by
  rw [embed]
  exact (Schoolbook.expand a).symm

/-- **The normalized block product** is the negacyclic product in `Rg D`. -/
theorem block_product_normalized {D : Dims} (p : Plan) (hN : D.N = p.B * p.m) (x y : Mem D)
    (v : ℕ → Mem D)
    (hv : ∀ s < p.T, view p (v s) = ∑ i ∈ range p.B, ∑ j ∈ range p.B,
      if i + j = s then
        (p.T : Negacyclic (ZMod D.q) p.M) * view p (chunk p x i) * view p (chunk p y j)
      else 0) :
    embed D.N D.N (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) * fold3 D.N (spread p v) i) =
      embed D.N D.N x * embed D.N D.N y := by
  rw [embed_smul, lift_block_product p x y v hN hv, mul_assoc, half_pow_smul_T]

/-- **The coefficients after `reduce3` and `normalize`** are those of `a * b`. -/
theorem block_product_coeff {D : Dims} (p : Plan) (hN : D.N = p.B * p.m) (a b : Rg D)
    {x y : Mem D} (hx : ∀ i < D.N, x i = Schoolbook.coeff a i)
    (hy : ∀ i < D.N, y i = Schoolbook.coeff b i) (v : ℕ → Mem D)
    (hv : ∀ s < p.T, view p (v s) = ∑ i ∈ range p.B, ∑ j ∈ range p.B,
      if i + j = s then
        (p.T : Negacyclic (ZMod D.q) p.M) * view p (chunk p x i) * view p (chunk p y j)
      else 0)
    {i : ℕ} (hi : i < D.N) :
    ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) * fold3 D.N (spread p v) i =
      (a * b).coeffs ⟨i, hi⟩ := by
  rw [chunk_congr p (fun i h => hx i (hN ▸ h)), chunk_congr p (fun i h => hy i (hN ▸ h))] at hv
  have h := block_product_normalized p hN _ _ v hv
  rw [embed_schoolbook, embed_schoolbook] at h
  rw [← h, embed_coeffs]

end Final

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
