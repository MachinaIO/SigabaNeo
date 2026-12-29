import PE.ExpLUT.RunBlockAlt

/-!
# One more level of the block method for the pointwise products

The pointwise stage of the block route (`pointwise`, Enc site 85) multiplies `T` pairs of
length-`P` vectors by schoolbook, `T * P^2` calls of `LogMul`. The rest of the route reads each
product only through its `view`, i.e. modulo `X^M + 1` with `P = 2M`
(`recRoute_of_views`). One more level of the block method therefore needs only the negacyclic
product of the folded differences `diff p X`, `diff p Y` of length `M`, computed by an inner plan
`q` with `M = q.B * q.m` (`recInner`, `recInner_view`, `recRoute`, `recRoute_coeff`).

The inner first factor stays short: the level-one transform of a `16`-bounded input is bounded
by `16 T`, its fold by `32 T`, and the inner transform by `32 T T'` (`recInner_bound`). The inner
plan `recPlan S κ` has `T' = 2^(⌈log₂(⌈log₂(κ+1)⌉+1)⌉+1)` and `32 T T' ≤ K` for every `S` and `κ`
(`recPlan_size`, `recPlan_short`), so `LogMul` (which needs `zabs ≤ K`) stays exact.

`recSchedule` is `altSchedule` for an arbitrary input bound `c` with `c * T ≤ K` instead of the
fixed `16`, as needed to run the existing scalar schedule on the inner products.

Sections 6-12 lift this to the scalar schedule and the circuit run. `steps_reloc` relocates any
`Steps` derivation over an inner dimension record into `x1` at `64 N`. The map `recAddr`
moves only scratch at logical addresses in `[36 M, 48 M)` to a strided region beginning
at `61 M`. The shift becomes `gfa` and both input and output references stay contiguous.
`fits_schedule` checks the classification and logical bounds for every `κ`. `recSlot` and
`recPointwise` stage the folded differences, run the relocated `schedule u`, then copy back and
pad. `recScheduleNodes_ring` and `recSchedule_run` are the drop-ins for `altSchedule_ring` and
`altSchedule_run`. `recOut_blockCols` and `recOut_blockCols_dims` are the drop-ins for
`altOut_blockCols` with `recBlockCols`.

Cost: the inner pointwise grid has `T' * (4 q.m)^2 = 128 m^2 / B'` products per slot instead of
`P^2 = 16 m^2`, a factor `8 / B' = Θ(1 / log κ)`. The inner transforms cost `O(M B')` word
operations per slot, `O(N B')` per block product, below the outer transforms `O(N B)`.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset

section Algebra
variable {R : Type*} [CommRing R]

/-! ## 1. The views of the pointwise stage suffice -/

/-- The view of a length-`P` vector is the embedding of its folded difference. -/
theorem recView_diff (p : Plan) (x : Vec R) : view p x = embed p.M p.M (diff p x) := by
  have hX : (monoX p.M : Negacyclic R p.M) ^ p.M = -1 := monoX_pow_n
  rw [view, embed, embed, Plan.P, two_mul, sum_range_add]
  simp only [diff, sub_smul, sum_sub_distrib, pow_add, hX, neg_one_mul, smul_neg,
    sum_neg_distrib]
  abel

/-- **Views suffice.** Any pointwise stage whose slots have the views of `freq` gives the
block route. -/
theorem recRoute_of_views (p : Plan) {N : ℕ} (hN : N = p.B * p.m) (x y : Vec R) (F : ℕ → Vec R)
    (hF : ∀ k < p.T, view p (F k) = view p (freq p x y k)) :
    embed N N (fold3 N (spread p (trans p true F))) =
      (p.T : Negacyclic R N) * embed N N x * embed N N y := by
  refine altLift p hN x y _ fun s hs => ?_
  rw [← altResult p x y hs, result, altTrans p true F hs.le, altTrans p true _ hs.le]
  refine sum_congr rfl fun i hi => ?_
  rw [hF i (mem_range.mp hi)]

/-! ## 2. The inner block product -/

/-- The pointwise product of one slot by the inner plan `q`: the normalised block route of the
folded differences, padded by zeros to length `P`. -/
def recInner (p q : Plan) (c : R) (X Y : Vec R) : Vec R := fun i =>
  if i < p.M then c * fold3 p.M (spread q (result q (diff p X) (diff p Y))) i else 0

/-- The inner product has the view of the product of the views. -/
theorem recInner_view (p q : Plan) (hM : p.M = q.B * q.m) (c : R) (hc : c * (q.T : R) = 1)
    (X Y : Vec R) : view p (recInner p q c X Y) = view p X * view p Y := by
  have h1 : view p (recInner p q c X Y) = embed p.M p.M (recInner p q c X Y) := by
    rw [view]
    exact altEmbed_restrict _ _ _ _ (by unfold Plan.P; omega)
      (fun i hi => by rw [recInner, ite_eq_right (by omega)])
  have h2 : embed p.M p.M (recInner p q c X Y) =
      embed p.M p.M (fun i => c * fold3 p.M (spread q (result q (diff p X) (diff p Y))) i) := by
    unfold embed
    refine sum_congr rfl fun i hi => ?_
    rw [recInner, ite_eq_left (mem_range.mp hi)]
  rw [h1, h2, altEmbed_mul_left, altRoute q hM, ← recView_diff p X, ← recView_diff p Y,
    mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R, smul_smul, hc, one_smul]

/-- The inner product is a valid pointwise stage: its views are those of `freq`. -/
theorem recInner_freq (p q : Plan) (hM : p.M = q.B * q.m) (c : R) (hc : c * (q.T : R) = 1)
    (x y : Vec R) (k : ℕ) :
    view p (recInner p q c (trans p false (chunk p x) k) (trans p false (chunk p y) k)) =
      view p (freq p x y k) := by
  rw [recInner_view p q hM c hc, freq, altCyclic]

/-- **The recursive block route.** Replacing every pointwise cyclic product by the inner block
product still gives `T` times the negacyclic product. -/
theorem recRoute (p q : Plan) {N : ℕ} (hN : N = p.B * p.m) (hM : p.M = q.B * q.m) (c : R)
    (hc : c * (q.T : R) = 1) (x y : Vec R) :
    embed N N (fold3 N (spread p (trans p true (fun k =>
      recInner p q c (trans p false (chunk p x) k) (trans p false (chunk p y) k))))) =
      (p.T : Negacyclic R N) * embed N N x * embed N N y :=
  recRoute_of_views p hN x y _ fun k _ => recInner_freq p q hM c hc x y k

end Algebra

/-- The inner normalisation constant `2^(-(l'+1))`. -/
abbrev recScale (D : Dims) (q : Plan) : ZMod D.q := ((2 : ZMod D.q) ^ (D.K - 1)) ^ (q.l + 1)

/-- The recursive pointwise stage on the ring coefficients of `x` and `y`. -/
def recFreq (D : Dims) (p q : Plan) (x y : Vec (ZMod D.q)) (k : ℕ) : Vec (ZMod D.q) :=
  recInner p q (recScale D q) (trans p false (chunk p x) k) (trans p false (chunk p y) k)

/-- **The normalised recursive route computes the ring product**, over `ZMod (2^K - 1)`. -/
theorem recRoute_ring (D : Dims) (p q : Plan) (hN : D.N = p.B * p.m) (hM : p.M = q.B * q.m)
    (x y : Rg D) :
    embed D.N D.N (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) *
      fold3 D.N (spread p (trans p true
        (recFreq D p q (Schoolbook.coeff x) (Schoolbook.coeff y)))) i) = x * y := by
  unfold recFreq
  rw [altEmbed_mul_left, recRoute p q hN hM _ (altNormalize q D)]
  have ex : embed D.N D.N (Schoolbook.coeff x) = x := (Schoolbook.expand x).symm
  have ey : embed D.N D.N (Schoolbook.coeff y) = y := (Schoolbook.expand y).symm
  rw [ex, ey, mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod D.q), smul_smul,
    altNormalize, one_smul]

/-- The coefficientwise form of `recRoute_ring`, the drop-in for `altRoute_coeff`. -/
theorem recRoute_coeff (D : Dims) (p q : Plan) (hN : D.N = p.B * p.m) (hM : p.M = q.B * q.m)
    (x y : Rg D) {k : ℕ} (hk : k < D.N) :
    ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) *
      fold3 D.N (spread p (trans p true
        (recFreq D p q (Schoolbook.coeff x) (Schoolbook.coeff y)))) k =
      Schoolbook.coeff (x * y) k := by
  have e := congrArg (fun z : Rg D => z.coeffs ⟨k, hk⟩) (recRoute_ring D p q hN hM x y)
  rw [altCoeff _ _ _ (by omega), ite_eq_left hk, ite_eq_right (by omega), sub_zero] at e
  rw [e, Schoolbook.coeff, dite_eq_left hk]

/-! ## 3. The inner first factor stays short -/

theorem recDiff_bound {Q : ℕ} (p : Plan) (X : Vec (ZMod Q)) {c : ℕ}
    (hX : ∀ i, zabs (X i) ≤ c) (i : ℕ) : zabs (diff p X i) ≤ 2 * c :=
  (zabs_sub_le _ _).trans (by have := hX i; have := hX (p.M + i); omega)

/-- The first factor of every inner pointwise product: the level-one transform of a `c`-bounded
input, folded and transformed by the inner plan, is bounded by `2 c T T'`. -/
theorem recInner_bound (p q : Plan) {Q : ℕ} (x : Vec (ZMod Q)) {c : ℕ}
    (hx : ∀ i < p.B * p.m, zabs (x i) ≤ c) (k : ℕ) (inv : Bool) (j i : ℕ) :
    zabs (trans q inv (chunk q (diff p (trans p false (chunk p x) k))) j i) ≤
      2 * (c * p.T) * q.T :=
  altTrans_bound q _ (fun t _ => recDiff_bound p _ (fun i => altTrans_bound p x hx false k i) t)
    inv j i

/-- The staged inner first factor (the fold of a level-one slot) is bounded by `32 T`. -/
theorem recStage_bound (p : Plan) {Q : ℕ} (x : Vec (ZMod Q))
    (hx : ∀ i < p.B * p.m, zabs (x i) ≤ 16) (k i : ℕ) :
    zabs (diff p (trans p false (chunk p x) k) i) ≤ 32 * p.T := by
  have := recDiff_bound p _ (fun i => altTrans_bound p x hx false k i) i
  omega

/-! ## 4. The inner plan -/

/-- `l' = ⌈log₂ (l+1)⌉` with `l = ⌈log₂ (κ+1)⌉`, and `d'` with `M = B'^2 d'`. -/
def recPlan (S κ : ℕ) : Plan where
  l := Nat.clog 2 (Nat.clog 2 (κ + 1) + 1)
  d := 2 ^ (Dim.addr S + 2 + Nat.clog 2 (κ + 1) - Nat.clog 2 (Nat.clog 2 (κ + 1) + 1))
  hd := by positivity

theorem recClog_le (n : ℕ) : Nat.clog 2 (n + 1) ≤ n + 1 :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem recPow_eq (a b c d : ℕ) (h : a + b + 1 = c + (c + d)) :
    2 * (2 ^ a * 2 ^ b) = 2 ^ c * (2 ^ c * 2 ^ d) := by
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ', h]

/-- The inner plan splits the auxiliary ring of the outer plan. -/
theorem recPlan_size (S κ : ℕ) : (altPlan S κ).M = (recPlan S κ).B * (recPlan S κ).m := by
  have h := recClog_le (Nat.clog 2 (κ + 1))
  simp only [Plan.M, Plan.m, Plan.B, altPlan, recPlan]
  exact recPow_eq _ _ _ _ (by omega)

theorem recK_ge (S κ : ℕ) :
    8 * (16 * (κ + 1)) * (16 + 4 * Nat.clog 2 (κ + 1)) ≤ (Dim.dims S κ).K := by
  show _ ≤ Dim.modBits S κ
  simp only [Dim.modBits, Dim.volume, Dim.unit, Dim.logUnit]
  have h1 : 16 * (κ + 1) ≤ (Dim.addr S + 16) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 16 + 4 * Nat.clog 2 (κ + 1) ≤ Dim.addr S + 16 + 4 * Nat.clog 2 (κ + 1) := by omega
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)

/-- **The inner first factor fits `LogMul`**: `32 T T' ≤ K` for every `S` and `κ`. -/
theorem recPlan_short (S κ : ℕ) : 32 * (altPlan S κ).T * (recPlan S κ).T ≤ (Dim.dims S κ).K := by
  have hK := recK_ge S κ
  have h1 := altPow_clog κ
  have h2 := altPow_clog (Nat.clog 2 (κ + 1))
  rw [Plan.T_eq, Plan.T_eq, pow_succ, pow_succ]
  simp only [altPlan, recPlan]
  generalize Nat.clog 2 (κ + 1) = l at *
  generalize 2 ^ Nat.clog 2 (l + 1) = C at *
  generalize 2 ^ l = A at *
  calc 32 * (A * 2) * (C * 2) ≤ 32 * (2 * (κ + 1) * 2) * (2 * (l + 1) * 2) := by gcongr
    _ ≤ 8 * (16 * (κ + 1)) * (16 + 4 * l) := by
        nlinarith [Nat.zero_le (κ * l), Nat.zero_le κ, Nat.zero_le l]
    _ ≤ _ := hK

/-- The inner plan alone satisfies the `short` field of `Ready`. -/
theorem recPlan_short_inner (S κ : ℕ) : 16 * (recPlan S κ).T ≤ (Dim.dims S κ).K := by
  have := recPlan_short S κ
  have : 1 ≤ (altPlan S κ).T := (altPlan S κ).T_pos
  have := Nat.mul_le_mul_right (recPlan S κ).T (Nat.mul_le_mul_left 32 this)
  omega

/-- Every inner `LogMul` of the recursive route on `dims S κ` has a first factor with
`zabs ≤ K`. -/
theorem recInner_short (S κ : ℕ) {Q : ℕ} (x : Vec (ZMod Q))
    (hx : ∀ i < (altPlan S κ).B * (altPlan S κ).m, zabs (x i) ≤ 16) (k j i : ℕ) :
    zabs (trans (recPlan S κ) false
      (chunk (recPlan S κ) (diff (altPlan S κ) (trans (altPlan S κ) false
        (chunk (altPlan S κ) x) k))) j i) ≤ (Dim.dims S κ).K := by
  refine (recInner_bound _ _ x hx k false j i).trans ?_
  have := recPlan_short S κ
  calc 2 * (16 * (altPlan S κ).T) * (recPlan S κ).T
      = 32 * (altPlan S κ).T * (recPlan S κ).T := by ring
    _ ≤ _ := this

/-! ## 5. The scalar schedule for any input bound -/

variable {D : Dims} {κ : ℕ} {u : Units} {e : Env} {p : Plan}

/-- `altSchedule` for a first factor bounded by any `c` with `c * T ≤ K` (instead of `16` and
the `short` field of `Ready`). This runs the scalar schedule on the inner products, whose first
factors are bounded by `32 T`. -/
theorem recSchedule (r : Ready p D e) (f : Mem D) (x y : Vec (ZMod D.q)) {c : ℕ}
    (hx : Has f (56 * D.N) D.N x) (hy : Has f (57 * D.N) D.N y)
    (hshort : ∀ i < D.N, zabs (x i) ≤ c) (hc : c * p.T ≤ D.K) :
    ∃ g, Steps D κ u e (schedule u) f g ∧
      Has g (52 * D.N) D.N (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) *
        fold3 D.N (spread p (result p x y)) i) ∧
      ∀ c, 56 * D.N ≤ c → c ≠ 60 * D.N → g c = f c := by
  have hlim := r.reserve
  have hN := D.N_pos
  have h8 := r.area
  have hW := r.width
  have e60 : (ix 60).eval κ e = 60 * D.N := by simp [ix, Index.eval, Size.eval, r.n]
  have s0 := Steps.cell (D := D) (κ := κ) (u := u) (a := .sub) (f := f)
    r.k e60 (by omega) e60 (by omega) e60 (by omega) (by intro h; cases h)
  set f0 := Function.update f (60 * D.N) (calcAt D .sub (f (60 * D.N)) (f (60 * D.N))) with hf0
  have f0z : f0 (60 * D.N) = 0 := by rw [hf0, Function.update_self, calcAt, sub_self]
  have f0e : ∀ c, c ≠ 60 * D.N → f0 c = f c := fun c hc => Function.update_of_ne hc _ _
  obtain ⟨f1, s1, g1, i1⟩ := altLoad (κ := κ) (u := u) r (Or.inl rfl) f0 x f0z
    (fun i hi => by rw [f0e _ (by omega)]; exact hx i hi)
  obtain ⟨f2, s2, g2, i2⟩ := altPass (κ := κ) (u := u) r false (src := 0) (dst := 8)
    (by omega) (by omega) rfl rfl (by omega) f1 (chunk p x) (by simpa using g1)
    (by rw [i1 _ (by omega), f0z])
  obtain ⟨f3, s3, g3, i3⟩ := altLoad (κ := κ) (u := u) r (Or.inr rfl) f2 y
    (by rw [i2 _ (by omega) (by omega), i1 _ (by omega), f0z])
    (fun i hi => by rw [i2 _ (by omega) (by omega), i1 _ (by omega), f0e _ (by omega)];
                    exact hy i hi)
  obtain ⟨f4, s4, g4, i4⟩ := altPass (κ := κ) (u := u) r false (src := 0) (dst := 16)
    (by omega) (by omega) rfl rfl (by omega) f3 (chunk p y) (by simpa using g3)
    (by rw [i3 _ (by omega), i2 _ (by omega) (by omega), i1 _ (by omega), f0z])
  have gx : GridHas p f4 (8 * D.N) (trans p false (chunk p x)) := by
    intro k hk t ht
    have := altSlot_bound r hk ht
    rw [i4 _ (by omega) (by omega), i3 _ (by omega)]
    exact g2 k hk t ht
  have hsx : ∀ k < p.T, ∀ i < p.P, zabs (trans p false (chunk p x) k i) ≤ D.K := by
    intro k _ i _
    exact (altTrans_bound p x (c := c) (fun i hi => hshort i (by rw [r.size]; exact hi))
      false k i).trans hc
  obtain ⟨f5, s5, g5, i5⟩ := altPointwise (κ := κ) (u := u) r f4 _ _ gx g4 hsx
  obtain ⟨f6, s6, g6, i6⟩ := altPass (κ := κ) (u := u) r true (src := 24) (dst := 8)
    (by omega) (by omega) rfl rfl (by omega) f5 (freq p x y) g5
    (by rw [i5 _ (by omega), i4 _ (by omega) (by omega), i3 _ (by omega),
      i2 _ (by omega) (by omega), i1 _ (by omega), f0z])
  have s7 := altWipe (D := D) (κ := κ) (u := u) (e := e) (b := 52) (sz := .mul 3 "N")
    (n := 3 * D.N) r.k r.n (by simp [Size.eval, r.n]) (by omega) f6
  set f7 := altWiped f6 (52 * D.N) (3 * D.N) with hf7
  have g7 : GridHas p f7 (8 * D.N) (result p x y) := by
    intro k hk t ht
    have := altSlot_bound r hk ht
    rw [hf7, altWiped, ite_eq_right (by omega)]
    exact g6 k hk t ht
  obtain ⟨f8, s8, g8, i8⟩ := altScatter (κ := κ) (u := u) r f7 _ g7
    (fun c hc => by rw [hf7, altWiped, ite_eq_left (by omega)])
  obtain ⟨f9, s9, g9, i9⟩ := altReduce3 (κ := κ) (u := u) r f8 _ g8
  obtain ⟨f10, s10, g10, i10⟩ := altNormalizeSteps (κ := κ) (u := u) r f9 _ g9
  refine ⟨f10, ?_, g10, fun c hc hc60 => ?_⟩
  · unfold schedule
    exact Steps.append (Steps.append (Steps.append (Steps.append s0 s1) s2) s3)
      (Steps.cons s4 (Steps.cons s5 (Steps.cons s6 (Steps.cons s7 (Steps.cons s8
        (Steps.cons s9 s10))))))
  · rw [i10 c (by omega), i9 c (by omega) (by omega), i8 c (by omega) (by omega), hf7, altWiped,
      ite_eq_right (by omega), i6 c (by omega) (by omega), i5 c (by omega), i4 c (by omega) (by omega),
      i3 c (by omega), i2 c (by omega) (by omega), i1 c (by omega), f0e c hc60]


/-! ## 6. Relocation of a scalar schedule

A `Steps` derivation over an inner dimension record `recDims D e2` (same `K`, ring degree
`2^e2`) is moved into `x1` at offset `z * N`. The compiler prefixes names with `g` and
replaces each scaled `fs` coefficient by `gfa`. The boolean `recListOK` checks the
supported syntax. The predicate `fitsL` verifies the logical address of each access
under its loop bounds. The relocation does not use `limit` of the inner record. -/

/-- The inner dimension record: the same modulus, ring degree `2^e2`. -/
def recDims (D : Dims) (e2 : ℕ) (h2 : 2 * 2 ^ D.b ∣ 2 ^ e2) (hlt : 2 ^ D.b < 2 ^ e2) : Dims :=
  { D with e := e2, h2 := h2, hlt := hlt }

/-- The renaming of the sizes and loop variables of an inner schedule. -/
def rnm (s : String) : String := "g" ++ s

theorem rnm_inj {a b : String} (h : rnm a = rnm b) : a = b := (String.append_right_inj "g").mp h

theorem rnm_ne_K (s : String) : rnm s ≠ "K" := by
  intro h; have := congrArg String.toList h; simp [rnm] at this

theorem rnm_ne_N (s : String) : rnm s ≠ "N" := by
  intro h; have := congrArg String.toList h; simp [rnm] at this

def rS : Size → Size
  | .const n => .const n
  | .kappa => .kappa
  | .var x => .var (rnm x)
  | .add a b => .add (rS a) (rS b)
  | .mul a b => .mul (rS a) (rS b)
  | .clog2 a => .clog2 (rS a)
  | .pow2 a => .pow2 (rS a)

/-- The logical schedule has a step size which need never be bound in the circuit. -/
def recEnv (e : Env) (q : Plan) : Env :=
  fun s => if s = "fs" then q.step else e (rnm s)

/-- The physical stride of one logical step is the auxiliary degree. -/
structure RecCorr (M B : ℕ) (e v : Env) : Prop where
  read : ∀ s, s ≠ "fs" → e (rnm s) = v s
  degree : v "N" = M
  stride : e "gfb" = B
  shift : e "gfa" = B * v "fs"

theorem rS_eval {M B : ℕ} {v : Env} (h : RecCorr M B e v) (a : Size)
    (ha : "fs" ∉ a.vars) : (rS a).eval κ e = a.eval κ v := by
  induction a with
  | var s => exact h.read s (by simpa [Size.vars, ne_comm] using ha)
  | _ => simp_all [rS, Size.eval, Size.vars]

/-- The logical interval [36M,48M) is backed by a sparse interval above all dense data. -/
def recAddr (M B x : ℕ) : ℕ :=
  if 36 * M ≤ x ∧ x < 48 * M then 61 * M + B * (x - 36 * M) else x

def recSpan (M B : ℕ) := 61 * M + B * (12 * M)

theorem recAddr_lt {M B x : ℕ} (hb : 0 < B) (hx : x < 61 * M) :
    recAddr M B x < recSpan M B := by
  unfold recAddr recSpan
  split
  · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) hb) _
  · omega

theorem recAddr_inj {M B x y : ℕ} (hb : 0 < B) (hx : x < 61 * M) (hy : y < 61 * M)
    (h : recAddr M B x = recAddr M B y) : x = y := by
  unfold recAddr at h
  split_ifs at h with h1 h2 h2
  · have := Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    omega
  all_goals omega

def stripeBase (b : Size) : Bool :=
  decide (b = .mul 36 "N" ∨ b = .add (.mul 36 "N") "fp")

/-- Check the form of each scratch address. Dense references cannot use the logical shift. -/
def recIndexOK (i : Index) : Bool :=
  if stripeBase i.base then
    decide (i.terms = [("fi",1)] ∨ i.terms = [("fi",1),("fj",1)] ∨
      i.terms = [("fk",Size.var "fs"),("fi",1)])
  else
    decide ("fs" ∉ i.base.vars) &&
      i.terms.all fun t => decide (t.1 ≠ "fs" ∧ "fs" ∉ t.2.vars)

/-- Loop binders must preserve the quantities used to compile the scratch addresses. -/
def recBinderOK (s : String) (a : Size) : Bool :=
  decide (s ∉ ["N","fb","fa","fs"] ∧ "fs" ∉ a.vars)

mutual
def recNodeOK : Node → Bool
  | .call _ _ ins outs => (ins ++ outs).all fun r => recIndexOK r.idx
  | .seq ns => recListOK ns
  | .loop s a n => recBinderOK s a && recNodeOK n
  | _ => false
def recListOK : List Node → Bool
  | [] => true
  | n :: ns => recNodeOK n && recListOK ns
end

set_option maxRecDepth 10000 in
theorem recSyntax (u : Units) : recListOK (schedule u) = true := by rfl

/-- Every ordinary reference stays contiguous. The second scratch copy begins one
scaled period later. The only scaled coefficients needed are B and B times step. -/
def rI (z : ℕ) (i : Index) : Index :=
  let origin := Size.mul (.const z) "N"
  if stripeBase i.base then
    let start := Size.add origin (.mul 61 "gN")
    let b := if i.base = .mul 36 "N" then start else start + Size.mul "gfb" "gfp"
    ⟨b, i.terms.map fun t => (rnm t.1, if t.2 = Size.var "fs" then Size.var "gfa" else Size.var "gfb")⟩
  else
    ⟨.add origin (rS i.base), i.terms.map fun t => (rnm t.1, rS t.2)⟩

/-- Bounding the whole logical address also certifies the base classification. -/
def fitsI (κ M : ℕ) (v : Env) (i : Index) : Prop :=
  i.eval κ v < 61 * M ∧
  (stripeBase i.base = true ↔ 36 * M ≤ i.eval κ v ∧ i.eval κ v < 48 * M)

theorem rI_eval {M B : ℕ} {v : Env} (h : RecCorr M B e v) (z : ℕ) (i : Index)
    (ho : recIndexOK i = true) (hf : fitsI κ M v i) :
    (rI z i).eval κ e = z * e "N" + recAddr M B (i.eval κ v) := by
  obtain ⟨b,ts⟩ := i
  obtain ⟨_,hr⟩ := hf
  simp only [recIndexOK, rI] at ho ⊢
  by_cases hs : stripeBase b = true
  · rw [ite_eq_left hs] at ho ⊢
    rw [recAddr, ite_eq_left (hr.mp hs)]
    have hn : e "gN" = M := (h.read "N" (by decide)).trans h.degree
    have hp : e "gfp" = v "fp" := h.read "fp" (by decide)
    have hi : e (rnm "fi") = v "fi" := h.read "fi" (by decide)
    have hj : e (rnm "fj") = v "fj" := h.read "fj" (by decide)
    have hk : e (rnm "fk") = v "fk" := h.read "fk" (by decide)
    rcases of_decide_eq_true hs with rfl | rfl <;>
      rcases of_decide_eq_true ho with rfl | rfl | rfl <;>
      simp [Index.eval, Size.eval, hn, hp, hi, hj, hk, h.degree, h.stride, h.shift,
        add_assoc] <;> ring
  · rw [ite_eq_right hs] at ho ⊢
    rw [recAddr, ite_eq_right (mt hr.mpr hs)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ho
    simp only [Index.eval, Size.eval, rS_eval h b ho.1, List.map_map, add_assoc]
    congr 2
    congr 1
    apply List.map_congr_left
    intro t ht
    simp [rS_eval h _ (ho.2 t ht).2, h.read _ (ho.2 t ht).1]

theorem stripeBase_mul (b : ℕ) :
    stripeBase (.mul (.const b) "N") = decide (b = 36) := by
  simp [stripeBase, show (36 : Size) = Size.const 36 from rfl]

theorem stripeBase_add (b : ℕ) (a : Size) :
    stripeBase (.add (.mul (.const b) "N") a) = decide (b = 36 ∧ a = "fp") := by
  simp [stripeBase, show (36 : Size) = Size.const 36 from rfl]

def rRef (z : ℕ) (r : Ref) : Ref := ⟨r.buf, rI z r.idx⟩

mutual
/-- Structural recursion makes the compiled schedule reduce definitionally in the circuit. -/
def rN (z : ℕ) : Node → Node
  | .call op ps ins outs => .call op ps (ins.map (rRef z)) (outs.map (rRef z))
  | .seq ns => .seq (rNs z ns)
  | .loop i n b => .loop (rnm i) (rS n) (rN z b)
  | n => n

def rNs (z : ℕ) : List Node → List Node
  | [] => []
  | n :: ns => rN z n :: rNs z ns
end

theorem rNs_map (z : ℕ) (ns : List Node) : rNs z ns = ns.map (rN z) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [rNs, ih]

theorem rN_body (z : ℕ) (ns : List Node) : rN z (bodyNode ns) = bodyNode (ns.map (rN z)) := by
  match ns with
  | [] => simp [bodyNode, rN, rNs_map]
  | [n] => simp [bodyNode]
  | a :: b :: t => simp [bodyNode, rN, rNs_map]

theorem rN_instr (z : ℕ) (a : Action) (i j r : Index) :
    rN z (instr u a i j r) = instr u a (rI z i) (rI z j) (rI z r) := by
  simp [instr, rN, rRef]

theorem rN_repeat (z : ℕ) (i : String) (sz : Size) (ns : List Node) :
    rN z (repeatNode i sz ns) = repeatNode (rnm i) (rS sz) (ns.map (rN z)) := by
  simp [repeatNode, rN, rN_body]

mutual
/-- Every address has the right classification and lies below `61 L`, for all values of its loop variables. -/
def fitsN (κ L : ℕ) : Env → Node → Prop
  | e, .call _ _ ins outs => ∀ r ∈ ins ++ outs, fitsI κ L e r.idx
  | e, .seq ns => fitsL κ L e ns
  | e, .loop i sz b => ∀ j < sz.eval κ e, fitsN κ L (bindVar e i j) b
  | _, _ => True
def fitsL (κ L : ℕ) : Env → List Node → Prop
  | _, [] => True
  | e, n :: ns => fitsN κ L e n ∧ fitsL κ L e ns
end

theorem fitsL_append {L : ℕ} {e : Env} (a b : List Node) :
    fitsL κ L e (a ++ b) ↔ fitsL κ L e a ∧ fitsL κ L e b := by
  induction a with
  | nil => simp [fitsL]
  | cons n a ih => simp [fitsL, ih, and_assoc]

theorem fitsN_body {L : ℕ} {e : Env} (ns : List Node) :
    fitsN κ L e (bodyNode ns) ↔ fitsL κ L e ns := by
  match ns with
  | [] => simp [bodyNode, fitsN, fitsL]
  | [n] => simp [bodyNode, fitsL]
  | a :: b :: t => simp [bodyNode, fitsN]

theorem fits_instr {L : ℕ} {e : Env} {a : Action} {i j r : Index} :
    fitsL κ L e [instr u a i j r] ↔ fitsI κ L e i ∧ fitsI κ L e j ∧ fitsI κ L e r := by
  simp [fitsL, fitsN, instr]

theorem fits_repeat {L : ℕ} {e : Env} {i : String} {sz : Size} {ns : List Node} :
    fitsL κ L e [repeatNode i sz ns] ↔ ∀ j < sz.eval κ e, fitsL κ L (bindVar e i j) ns := by
  simp [fitsL, fitsN, repeatNode, fitsN_body]

theorem recList_append (a b : List Node) :
    recListOK (a ++ b) = true ↔ recListOK a = true ∧ recListOK b = true := by
  induction a with
  | nil => simp [recListOK]
  | cons n a ih => simp [recListOK, ih, and_assoc]

theorem recNode_body (ns : List Node) : recNodeOK (bodyNode ns) = recListOK ns := by
  match ns with
  | [] => simp [bodyNode, recNodeOK]
  | [n] => simp [bodyNode, recListOK]
  | a :: b :: t => simp [bodyNode, recNodeOK]

theorem recList_instr {a : Action} {i j r : Index} :
    recListOK [instr u a i j r] = true ↔
      recIndexOK i = true ∧ recIndexOK j = true ∧ recIndexOK r = true := by
  simp [instr, recListOK, recNodeOK]

theorem recList_repeat {i : String} {a : Size} {ns : List Node} :
    recListOK [repeatNode i a ns] = true ↔ recBinderOK i a = true ∧ recListOK ns = true := by
  simp [repeatNode, recListOK, recNodeOK, recNode_body]

theorem recCorr_bind {M B : ℕ} {v : Env} (h : RecCorr M B e v) {i : String} {a : Size}
    (ho : recBinderOK i a = true) (j : ℕ) :
    RecCorr M B (bindVar e (rnm i) j) (bindVar v i j) := by
  simp only [recBinderOK, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at ho
  obtain ⟨⟨hn, hb, ha, hs⟩, _⟩ := ho
  have hgb : "gfb" ≠ rnm i := fun he => hb (rnm_inj (a := i) (b := "fb") he.symm)
  have hga : "gfa" ≠ rnm i := fun he => ha (rnm_inj (a := i) (b := "fa") he.symm)
  refine ⟨fun s hfs => ?_, by simp [bindVar, Ne.symm hn, h.degree],
    by simp [bindVar, hgb, h.stride], by simp [bindVar, hga, Ne.symm hs, h.shift]⟩
  by_cases hi : s = i
  · subst hi; simp [bindVar]
  · have : rnm s ≠ rnm i := fun he => hi (rnm_inj he)
    simp [bindVar, hi, this, h.read s hfs]

/-- Relocation into the physical scratch interval preserves all logical cells. -/
theorem steps_reloc {e2 : ℕ} {h2 : 2 * 2 ^ D.b ∣ 2 ^ e2} {hlt : 2 ^ D.b < 2 ^ e2}
    {z M B : ℕ} {e' : Env} {ns : List Node} {f g : Mem (recDims D e2 h2 hlt)}
    (hs : Steps (recDims D e2 h2 hlt) κ u e' ns f g) (hb : 0 < B) :
    recListOK ns = true → fitsL κ M e' ns → ∀ (e : Env) (F : Mem D),
      RecCorr M B e e' → e "K" = D.K → e "N" = D.N → z * D.N + recSpan M B ≤ limit D →
      (∀ x < 61 * M, F (z * D.N + recAddr M B x) = f x) →
      ∃ G, Steps D κ u e (ns.map (rN z)) F G ∧
        (∀ x < 61 * M, G (z * D.N + recAddr M B x) = g x) ∧
        ∀ y, (y < z * D.N ∨ z * D.N + recSpan M B ≤ y) → G y = F y := by
  induction hs with
  | nil => intro _ _ e F _ _ _ _ hF; exact ⟨F, Steps.nil, hF, fun _ _ => rfl⟩
  | @cell e' a i j r x y w f hk hi hx hj hy hr hw hshort =>
    intro ho hfit e F hc hK hN hL hF
    obtain ⟨oi, oj, orr⟩ := recList_instr.mp ho
    obtain ⟨fi, fj, fr⟩ := fits_instr.mp hfit
    have bx := hi ▸ fi.1
    have bj := hj ▸ fj.1
    have bw := hr ▸ fr.1
    have ei := rI_eval hc z i oi fi
    have ej := rI_eval hc z j oj fj
    have er := rI_eval hc z r orr fr
    rw [hN, hi] at ei
    rw [hN, hj] at ej
    rw [hN, hr] at er
    have := recAddr_lt hb bx
    have := recAddr_lt hb bj
    have := recAddr_lt hb bw
    have c := Steps.cell (D := D) (κ := κ) (u := u) (a := a) (f := F) hK ei (by omega) ej
      (by omega) er (by omega) (fun ha => by rw [hF x bx]; exact hshort ha)
    refine ⟨_, by simpa [rN_instr] using c, fun t ht => ?_, fun t ht => ?_⟩
    · by_cases htw : t = w
      · subst htw
        rw [Function.update_self, Function.update_self, hF x bx, hF y bj]
        cases a <;> rfl
      · have hne := mt (recAddr_inj hb ht bw) htw
        rw [Function.update_of_ne (by omega), Function.update_of_ne htw, hF t ht]
    · rw [Function.update_of_ne (by omega)]
  | @append e' ns ts f g k ha hbb iha ihb =>
    intro ho hfit e F hc hK hN hL hF
    rw [fitsL_append] at hfit
    rw [recList_append] at ho
    obtain ⟨G1, s1, r1, o1⟩ := iha ho.1 hfit.1 e F hc hK hN hL hF
    obtain ⟨G2, s2, r2, o2⟩ := ihb ho.2 hfit.2 e G1 hc hK hN hL r1
    exact ⟨G2, by rw [List.map_append]; exact s1.append s2, r2,
      fun y hy => (o2 y hy).trans (o1 y hy)⟩
  | @loop e' i sz ns n v hn step ih =>
    intro ho hfit e F hc hK hN hL hF
    obtain ⟨oi, ons⟩ := recList_repeat.mp ho
    have hfit' : ∀ j < n, fitsL κ M (bindVar e' i j) ns := fun j hj =>
      fits_repeat.mp hfit j (by rw [hn]; exact hj)
    have hmap : [repeatNode i sz ns].map (rN z) =
        [repeatNode (rnm i) (rS sz) (ns.map (rN z))] := by
      simp [rN_repeat]
    rw [hmap]
    have ha := (of_decide_eq_true oi).2
    obtain ⟨G, hs, hI⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := rnm i)
      (sz := rS sz) (ns := ns.map (rN z)) (n := n) (f := F)
      (I := fun j G => (∀ x < 61 * M, G (z * D.N + recAddr M B x) = v j x) ∧
        ∀ y, (y < z * D.N ∨ z * D.N + recSpan M B ≤ y) → G y = F y)
      (by rw [rS_eval hc sz ha, hn]) ⟨hF, fun _ _ => rfl⟩ (fun j hj G ⟨g1, g2⟩ => by
        obtain ⟨G', s', r1, r2⟩ := ih j hj ons (hfit' j hj) (bindVar e (rnm i) j) G
          (recCorr_bind hc oi j)
          (by simp [bindVar, (rnm_ne_K i).symm, hK]) (by simp [bindVar, (rnm_ne_N i).symm, hN])
          hL g1
        exact ⟨G', s', r1, fun y hy => (r2 y hy).trans (g2 y hy)⟩)
    exact ⟨G, hs, hI.1, hI.2⟩
/-! ## 7. The addresses of the scalar schedule are below `61 N` -/

theorem fitsN_instr {L : ℕ} {e : Env} {a : Action} {i j r : Index} :
    fitsN κ L e (instr u a i j r) ↔ fitsI κ L e i ∧ fitsI κ L e j ∧ fitsI κ L e r := by
  simp [fitsN, instr]

theorem fitsN_repeat {L : ℕ} {e : Env} {i : String} {sz : Size} {ns : List Node} :
    fitsN κ L e (repeatNode i sz ns) ↔ ∀ j < sz.eval κ e, fitsL κ L (bindVar e i j) ns := by
  simp [fitsN, repeatNode, fitsN_body]

theorem recIdx {a b c d : ℕ} (ha : a < b) (hc : c < d) : d * a + c < d * b := by
  have := Nat.mul_le_mul_left d (show a + 1 ≤ b by omega)
  rw [Nat.mul_succ] at this
  omega

theorem recMul {a b : ℕ} (d : ℕ) (h : a < b) : d * a + d ≤ d * b := by
  have := Nat.mul_le_mul_left d (show a + 1 ≤ b by omega)
  rwa [Nat.mul_succ] at this

theorem recFacts (r : Ready p D e) :
    p.m * p.B = D.N ∧ p.P * p.T = 8 * D.N ∧ p.P ≤ 4 * D.N ∧ p.B ≤ p.T ∧ p.step * p.T = p.P ∧
      p.M = 2 * p.m ∧ p.P = 2 * p.M ∧ p.T = 2 * p.B ∧ p.m * p.T = 2 * D.N ∧ 0 < D.N ∧
      p.m ≤ D.N := by
  have h8 := r.area
  have hW := r.width
  have hs := r.size
  have hB := p.B_pos
  refine ⟨by rw [hs, mul_comm], by rw [mul_comm, h8], hW, by rw [Plan.T]; omega, p.shift_P, rfl,
    rfl, rfl, by rw [Plan.T, hs]; ring, D.N_pos, ?_⟩
  rw [hs]; exact Nat.le_mul_of_pos_left _ hB

theorem fits_wipe {b n : ℕ} {sz : Size} (hN : e "N" = D.N) (hn : sz.eval κ e = n)
    (h : (b = 0 ∧ n = 8 * D.N) ∨ (b = 52 ∧ n = 3 * D.N) ∨ (b = 36 ∧ n ≤ 8 * D.N)) :
    fitsN κ D.N e (wipe u b sz) := by
  simp only [wipe, fitsN_repeat, fitsL, fitsN_instr, and_true, hn]
  intro j hj
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;>
    simp [fitsI, stripeBase_mul, ix, Index.eval, Size.eval, bindVar, hN] <;> omega

theorem fits_load (r : Ready p D e) {src : ℕ} (hs : src = 56 ∨ src = 57) :
    fitsL κ D.N e (load u src) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := recFacts r
  simp only [load, fitsL, fitsN_repeat, fitsN_instr, and_true]
  refine ⟨fits_wipe (n := 8 * D.N) r.n (by simp [Size.eval, r.n]) (by simp), fun j hj i hi => ?_⟩
  simp [Size.eval, bindVar, r.b, r.m] at hj hi
  have := recMul p.m hj
  have := recMul p.P hj
  have := Nat.mul_le_mul_left p.P f4
  rcases hs with rfl | rfl <;> simp [fitsI, stripeBase_mul, ix, Index.eval, Size.eval, bindVar, r.n, r.m, r.period] <;> omega

theorem fits_pass (r : Ready p D e) (inv : Bool) {src dst : ℕ} (hs : src ≤ 24)
    (hd : dst ≤ 24) : fitsN κ D.N e (pass u inv src dst) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := recFacts r
  have := Nat.mul_le_mul_right D.N hs
  have := Nat.mul_le_mul_right D.N hd
  have ns : src ≠ 36 := by omega
  have nd : dst ≠ 36 := by omega
  simp only [pass, feed, pull, atSlot, fitsL, fitsN_repeat, fitsN_instr, and_true]
  intro k hk
  simp [Size.eval, r.count] at hk
  have := recMul p.P hk
  have := recMul p.step hk
  refine ⟨fun i hi => ?_, fun j hj => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
  · simp [Size.eval, bindVar, r.period] at hi
    simp [fitsI, stripeBase_mul, ix, Index.eval, Size.eval, bindVar, r.n, r.period, nd]
    omega
  · simp [Size.eval, bindVar, r.period, r.count] at hi hj
    have := recMul p.P hj
    cases inv <;> simp [fitsI, stripeBase_mul, stripeBase_add, ix, extra, Index.eval, Size.eval, bindVar, r.n, r.period, r.shift, ns, nd] <;>
      omega
  · simp [Size.eval, bindVar, r.period, r.count] at hi hj
    cases inv <;> simp [fitsI, stripeBase_mul, stripeBase_add, ix, extra, Index.eval, Size.eval, bindVar, r.n, r.period, r.shift, nd] <;>
      omega

theorem fits_pointwise (r : Ready p D e) :
    fitsN κ D.N e (pointwise u) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := recFacts r
  simp only [pointwise, grid, atSlot, fitsL, fitsN_repeat, fitsN_instr, and_true]
  intro k hk
  simp [Size.eval, r.count] at hk
  have := recMul p.P hk
  have r' := r.of_bind "fk" k (by decide)
  refine ⟨fits_wipe (n := 2 * p.P) r'.n (by simp [Size.eval, r'.period]) (by simp; omega), fun i hi j hj => ?_,
    fun i hi => ?_⟩
  · simp [Size.eval, bindVar, r.period] at hi hj
    simp [fitsI, stripeBase_mul, ix, Index.eval, Size.eval, bindVar, r.n, r.period]
    omega
  · simp [Size.eval, bindVar, r.period] at hi
    simp [fitsI, stripeBase_mul, stripeBase_add, ix, extra, Index.eval, Size.eval, bindVar, r.n, r.period]
    omega

theorem fits_scatter (r : Ready p D e) :
    fitsN κ D.N e (scatter u) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := recFacts r
  simp only [scatter, atSlot, fitsL, fitsN_repeat, fitsN_instr, and_true]
  intro k hk i hi
  simp [Size.eval, bindVar, r.count, r.aux] at hk hi
  have := recMul p.P hk
  have := recMul p.m hk
  simp [fitsI, stripeBase_mul, stripeBase_add, ix, extra, Index.eval, Size.eval, bindVar, r.n, r.period, r.aux, r.m]
  omega

theorem fits_reduce3 (r : Ready p D e) :
    fitsN κ D.N e (reduce3 u) := by
  simp only [reduce3, fitsL, fitsN_repeat, fitsN_instr, and_true]
  intro i hi
  simp [Size.eval, r.n] at hi
  simp [fitsI, stripeBase_mul, ix, Index.eval, Size.eval, bindVar, r.n]
  omega

theorem fits_normalize (r : Ready p D e) :
    fitsN κ D.N e (normalize u) := by
  simp only [normalize, fitsL, fitsN_repeat, fitsN_instr, and_true]
  intro j _ i hi
  simp [Size.eval, bindVar, r.n] at hi
  simp [fitsI, stripeBase_mul, ix, Index.eval, Size.eval, bindVar, r.n]
  omega

/-- **Every address of the scalar schedule is below `61 N`.** -/
theorem fits_schedule (r : Ready p D e) :
    fitsL κ D.N e (schedule u) := by
  have hN := D.N_pos
  unfold schedule
  rw [fitsL_append, fitsL_append, fitsL_append, fitsL_append]
  refine ⟨⟨⟨⟨?_, fits_load r (by omega)⟩, ?_⟩, fits_load r (by omega)⟩, ?_⟩
  · simp only [fitsL, and_true, fitsN_instr]
    simp [fitsI, stripeBase_mul, ix, Index.eval, Size.eval, r.n]
  · simp only [fitsL, and_true]
    exact fits_pass r false (by omega) (by omega)
  · simp only [fitsL, and_true]
    exact ⟨fits_pass r false (by omega) (by omega), fits_pointwise r,
      fits_pass r true (by omega) (by omega),
      fits_wipe (n := 3 * D.N) r.n (by simp [Size.eval, r.n]) (by simp), fits_scatter r,
      fits_reduce3 r, fits_normalize r⟩

/-! ## 8. The relocated inner schedule computes the inner product -/

/-- Both inputs and the output have contiguous, unchanged inner offsets. -/
theorem recInner_run {e2 : ℕ} {h2 : 2 * 2 ^ D.b ∣ 2 ^ e2} {hlt : 2 ^ D.b < 2 ^ e2} {q : Plan}
    {e' : Env} (r2 : Ready q (recDims D e2 h2 hlt) e') {z : ℕ}
    (hc : RecCorr (2 ^ e2) q.B e e')
    (hK : e "K" = D.K) (hN : e "N" = D.N) (hz : z * D.N + recSpan (2 ^ e2) q.B ≤ limit D)
    (F : Mem D) (a b : Vec (ZMod D.q)) {c : ℕ}
    (ha : Has F (z * D.N + 56 * 2 ^ e2) (2 ^ e2) a) (hb : Has F (z * D.N + 57 * 2 ^ e2) (2 ^ e2) b)
    (hshort : ∀ i < 2 ^ e2, zabs (a i) ≤ c) (hcK : c * q.T ≤ D.K) :
    ∃ G, Steps D κ u e ((schedule u).map (rN z)) F G ∧
      Has G (z * D.N + 52 * 2 ^ e2) (2 ^ e2) (fun i => recScale D q *
        fold3 (2 ^ e2) (spread q (result q a b)) i) ∧
      ∀ y, (y < z * D.N ∨ z * D.N + recSpan (2 ^ e2) q.B ≤ y) → G y = F y := by
  let D2 := recDims D e2 h2 hlt
  let f : Mem D2 := fun x => F (z * D.N + recAddr (2 ^ e2) q.B x)
  obtain ⟨g, hs, hg, -⟩ := recSchedule (κ := κ) (u := u) (D := D2) r2 f a b (c := c)
    (fun i hi => by
      change F (_ + recAddr _ _ (56 * 2 ^ e2 + i)) = _
      rw [recAddr, ite_eq_right (by omega), ← add_assoc]; exact ha i hi)
    (fun i hi => by
      change F (_ + recAddr _ _ (57 * 2 ^ e2 + i)) = _
      rw [recAddr, ite_eq_right (by omega), ← add_assoc]; exact hb i hi) hshort hcK
  obtain ⟨G, sG, rG, oG⟩ := steps_reloc (z := z) (M := 2 ^ e2) hs q.B_pos (recSyntax u)
    (fits_schedule r2) e F hc hK hN hz (fun x _ => rfl)
  refine ⟨G, sG, fun i hi => ?_, oG⟩
  have h := rG (52 * 2 ^ e2 + i) (by omega)
  rw [recAddr, ite_eq_right (by omega), ← add_assoc] at h
  exact h.trans (hg i hi)

/-- One loop over `fi` of an additive action, with arbitrary source addresses. -/
theorem recBinGen {E : Env} {sz : Size} {n γ : ℕ} {a : Action} (ha : a ≠ .mul) {A B C : Index}
    {σA σB : ℕ → ℕ} (hk : E "K" = D.K) (hsz : sz.eval κ E = n)
    (hA : ∀ i, A.eval κ (bindVar E "fi" i) = σA i) (hB : ∀ i, B.eval κ (bindVar E "fi" i) = σB i)
    (hC : ∀ i, C.eval κ (bindVar E "fi" i) = γ + i)
    (hlA : ∀ i < n, σA i < limit D) (hlB : ∀ i < n, σB i < limit D) (hlC : γ + n ≤ limit D)
    (hdA : ∀ i < n, σA i < γ ∨ γ + n ≤ σA i) (hdB : ∀ i < n, σB i < γ ∨ γ + n ≤ σB i)
    (w : Mem D) :
    ∃ w', Steps D κ u E [repeatNode "fi" sz [instr u a A B C]] w w' ∧
      (∀ t < n, w' (γ + t) = calcAt D a (w (σA t)) (w (σB t))) ∧
      ∀ c, (c < γ ∨ γ + n ≤ c) → w' c = w c := by
  let J : ℕ → Mem D → Prop := fun i g =>
    (∀ t < i, g (γ + t) = calcAt D a (w (σA t)) (w (σB t))) ∧
      ∀ c, (c < γ ∨ γ + i ≤ c) → g c = w c
  have hin : ∀ i < n, ∀ g, J i g → ∃ g', Steps D κ u (bindVar E "fi" i)
      [instr u a A B C] g g' ∧ J (i+1) g' := by
    intro i hi g ⟨g1, g2⟩
    have hk' : bindVar E "fi" i "K" = D.K := by simp [bindVar, hk]
    have c1 := Steps.cell (D := D) (κ := κ) (u := u) (a := a) (f := g)
      hk' (hA i) (hlA i hi) (hB i) (hlB i hi) (hC i) (by omega) (fun h => absurd h ha)
    refine ⟨_, c1, fun t ht => ?_, fun c hc => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · rw [Function.update_of_ne (by omega), g1 t ht]
      · have := hdA t hi
        have := hdB t hi
        rw [Function.update_self, g2 _ (by omega), g2 _ (by omega)]
    · rw [Function.update_of_ne (by omega), g2 c (by omega)]
  obtain ⟨g, hs, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := E) (i := "fi")
    (sz := sz) (n := n) (I := J) (f := w) hsz ⟨fun t h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩ hin
  exact ⟨g, hs, h1, h2⟩

/-! ## 9. The recursive pointwise stage -/

/-- The inner staging address `zN + b N' + fi`, with `N'` the size `gN`. -/
def stg (z b : ℕ) : Index := ⟨.add (.mul (.const z) "N") (.mul (.const b) "gN"), [("fi",1)]⟩

/-- One slot of the recursive pointwise stage: stage the folded differences of the two slots,
run the relocated inner schedule, copy its result to the output slot and zero the upper half. -/
def recSlot (u : Units) (z : ℕ) : List Node :=
  [repeatNode "fi" "fa"
      [instr u .sub (atSlot 8 "fk") (extra 8 "fa" [("fk","fp"),("fi",1)]) (stg z 56)],
    repeatNode "fi" "fa"
      [instr u .sub (atSlot 16 "fk") (extra 16 "fa" [("fk","fp"),("fi",1)]) (stg z 57)]] ++
    (schedule u).map (rN z) ++
    [repeatNode "fi" "fa" [instr u .add (stg z 52) (ix 60) (atSlot 24 "fk")],
     repeatNode "fi" "fa" [instr u .sub (extra 24 "fa" [("fk","fp"),("fi",1)])
       (extra 24 "fa" [("fk","fp"),("fi",1)]) (extra 24 "fa" [("fk","fp"),("fi",1)])]]

/-- The recursive pointwise stage, a drop-in for `pointwise u`. -/
def recPointwise (u : Units) (z : ℕ) : Node := repeatNode "fk" "ft" (recSlot u z)

theorem rnm_ne_fk (s : String) : rnm s ≠ "fk" := by
  intro h; have := congrArg String.toList h; simp [rnm] at this

theorem rnm_N : rnm "N" = "gN" := rfl

/-- **One recursive slot.** -/
theorem recSlot_run (r : Ready p D e) {e2 : ℕ} {h2 : 2 * 2 ^ D.b ∣ 2 ^ e2}
    {hlt : 2 ^ D.b < 2 ^ e2} {q : Plan} (r2 : Ready q (recDims D e2 h2 hlt) (recEnv e q))
    (hM : 2 ^ e2 = p.M) (hz : 64 * D.N + recSpan (2 ^ e2) q.B ≤ limit D) {k : ℕ} (hk : k < p.T)
    (g : Mem D) (x y : Vec (ZMod D.q)) (hx : Has g (8 * D.N + k * p.P) p.P x)
    (hy : Has g (16 * D.N + k * p.P) p.P y) (h60 : g (60 * D.N) = 0) {c0 : ℕ}
    (hs : ∀ i < p.P, zabs (x i) ≤ c0) (hc : 2 * c0 * q.T ≤ D.K) :
    ∃ g', Steps D κ u (bindVar e "fk" k) (recSlot u 64) g g' ∧
      Has g' (24 * D.N + k * p.P) p.P (recInner p q (recScale D q) x y) ∧
      ∀ w, (w < 24 * D.N + k * p.P ∨ 24 * D.N + k * p.P + p.P ≤ w) →
        (w < 64 * D.N ∨ 64 * D.N + recSpan (2 ^ e2) q.B ≤ w) → g' w = g w := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := recFacts r
  have hlim := r.reserve
  have hkP : p.P * k + p.P ≤ 8 * D.N := by have := recMul p.P hk; omega
  have hkP' : k * p.P = p.P * k := mul_comm _ _
  have r' := r.of_bind "fk" k (by decide)
  set E := bindVar e "fk" k with hE
  have hcor : RecCorr (2 ^ e2) q.B E (recEnv e q) := by
    refine ⟨fun s hs => ?_, r2.n, ?_, ?_⟩
    · simp [hE, bindVar, rnm_ne_fk, recEnv, hs]
    · simp [hE, bindVar]
      exact r2.b
    · simp [hE, bindVar, r2.shift, mul_comm q.B, q.shift_M]
      exact r2.aux
  have hspan : 61 * 2 ^ e2 ≤ recSpan (2 ^ e2) q.B := Nat.le_add_right _ _
  have hgN : e "gN" = 2 ^ e2 := by rw [← rnm_N]; exact r2.n
  -- stage the two folded differences
  obtain ⟨g1, s1, v1, o1⟩ := recBinGen (D := D) (κ := κ) (u := u) (E := E) (sz := "fa")
    (n := p.M) (γ := 64 * D.N + 56 * 2 ^ e2) (a := .sub) (by decide)
    (A := atSlot 8 "fk") (B := extra 8 "fa" [("fk","fp"),("fi",1)]) (C := stg 64 56)
    (σA := fun i => 8 * D.N + k * p.P + i) (σB := fun i => 8 * D.N + p.M + k * p.P + i)
    r'.k (by simp [Size.eval, r'.aux])
    (fun i => by simp [hE, atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring)
    (fun i => by simp [hE, extra, Index.eval, Size.eval, bindVar, r.n, r.period, r.aux]; ring)
    (fun i => by simp [stg, Index.eval, Size.eval, hgN, hE, bindVar, r.n])
    (fun i hi => by omega) (fun i hi => by omega) (by omega) (fun i hi => by omega)
    (fun i hi => by omega) g
  obtain ⟨g2, s2, v2, o2⟩ := recBinGen (D := D) (κ := κ) (u := u) (E := E) (sz := "fa")
    (n := p.M) (γ := 64 * D.N + 57 * 2 ^ e2) (a := .sub) (by decide)
    (A := atSlot 16 "fk") (B := extra 16 "fa" [("fk","fp"),("fi",1)]) (C := stg 64 57)
    (σA := fun i => 16 * D.N + k * p.P + i) (σB := fun i => 16 * D.N + p.M + k * p.P + i)
    r'.k (by simp [Size.eval, r'.aux])
    (fun i => by simp [hE, atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring)
    (fun i => by simp [hE, extra, Index.eval, Size.eval, bindVar, r.n, r.period, r.aux]; ring)
    (fun i => by simp [stg, Index.eval, Size.eval, hgN, hE, bindVar, r.n])
    (fun i hi => by omega) (fun i hi => by omega) (by omega) (fun i hi => by omega)
    (fun i hi => by omega) g1
  have ha : Has g2 (64 * D.N + 56 * 2 ^ e2) (2 ^ e2) (diff p x) := by
    intro t ht
    rw [o2 _ (by omega), v1 t (by omega), calcAt, diff, ← hx t (by omega),
      ← hx (p.M + t) (by omega)]
    congr 2; ring
  have hb : Has g2 (64 * D.N + 57 * 2 ^ e2) (2 ^ e2) (diff p y) := by
    intro t ht
    rw [v2 t (by omega), calcAt, diff, o1 _ (by omega), o1 _ (by omega),
      ← hy t (by omega), ← hy (p.M + t) (by omega)]
    congr 2; ring
  -- the inner schedule
  obtain ⟨g3, s3, v3, o3⟩ := recInner_run (κ := κ) (u := u) (e := E) r2 (z := 64) hcor r'.k r'.n
    hz g2 (diff p x) (diff p y) (c := 2 * c0) ha hb
    (fun i hi => (zabs_sub_le _ _).trans (by
      have := hs i (by omega); have := hs (p.M + i) (by omega); omega)) hc
  rw [hM] at v3
  -- copy out and zero the upper half
  obtain ⟨g4, s4, v4, o4⟩ := recBinGen (D := D) (κ := κ) (u := u) (E := E) (sz := "fa")
    (n := p.M) (γ := 24 * D.N + k * p.P) (a := .add) (by decide)
    (A := stg 64 52) (B := ix 60) (C := atSlot 24 "fk")
    (σA := fun i => 64 * D.N + 52 * p.M + i) (σB := fun _ => 60 * D.N)
    r'.k (by simp [Size.eval, r'.aux])
    (fun i => by simp [stg, Index.eval, Size.eval, hgN, hE, bindVar, r.n, hM])
    (fun i => by simp [ix, Index.eval, Size.eval, hE, bindVar, r.n])
    (fun i => by simp [hE, atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring)
    (fun i hi => by omega) (fun i hi => by omega) (by omega) (fun i hi => by omega)
    (fun i hi => by omega) g3
  obtain ⟨g5, s5, v5, o5⟩ := altZeroGen (D := D) (κ := κ) (u := u) (E := E) (sz := "fa")
    (n := p.M) (δ := 24 * D.N + k * p.P + p.M) (I := extra 24 "fa" [("fk","fp"),("fi",1)])
    r'.k (by simp [Size.eval, r'.aux])
    (fun i => by simp [hE, extra, Index.eval, Size.eval, bindVar, r.n, r.period, r.aux]; ring)
    (by omega) g4
  have z3 : g3 (60 * D.N) = 0 := by
    rw [o3 _ (by omega), o2 _ (by omega), o1 _ (by omega), h60]
  refine ⟨g5, ?_, fun t ht => ?_, fun w hw1 hw2 => ?_⟩
  · unfold recSlot
    exact Steps.append (Steps.append (Steps.cons s1 s2) s3) (Steps.cons s4 s5)
  · simp only [recInner]
    by_cases htM : t < p.M
    · rw [ite_eq_left htM, o5 _ (by omega), v4 t htM, calcAt, z3, add_zero]
      exact v3 t htM
    · rw [ite_eq_right htM]
      have := v5 (t - p.M) (by omega)
      rwa [show 24 * D.N + k * p.P + p.M + (t - p.M) = 24 * D.N + k * p.P + t by omega] at this
  · rw [o5 _ (by omega), o4 _ (by omega), o3 _ (by omega), o2 _ (by omega), o1 _ (by omega)]

/-- **The recursive pointwise stage** leaves the inner products of the slots at `8N` and `16N`
at `24N`. Only `[24N, 32N)` and the inner region `[64N, 64N + recSpan M q.B)` change. -/
theorem recPointwise_run (r : Ready p D e) {e2 : ℕ} {h2 : 2 * 2 ^ D.b ∣ 2 ^ e2}
    {hlt : 2 ^ D.b < 2 ^ e2} {q : Plan} (r2 : Ready q (recDims D e2 h2 hlt) (recEnv e q))
    (hM : 2 ^ e2 = p.M) (hz : 64 * D.N + recSpan (2 ^ e2) q.B ≤ limit D)
    (f : Mem D) (X Y : ℕ → Vec (ZMod D.q)) (hX : GridHas p f (8 * D.N) X)
    (hY : GridHas p f (16 * D.N) Y) (h60 : f (60 * D.N) = 0) {c0 : ℕ}
    (hs : ∀ k < p.T, ∀ i < p.P, zabs (X k i) ≤ c0) (hc : 2 * c0 * q.T ≤ D.K) :
    ∃ g, Steps D κ u e [recPointwise u 64] f g ∧
      GridHas p g (24 * D.N) (fun k => recInner p q (recScale D q) (X k) (Y k)) ∧
      ∀ w, (w < 24 * D.N ∨ 32 * D.N ≤ w) → (w < 64 * D.N ∨ 64 * D.N + recSpan (2 ^ e2) q.B ≤ w) →
        g w = f w := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := recFacts r
  have hslot : ∀ k < p.T, k * p.P + p.P ≤ 8 * D.N := by
    intro k hk; have := recMul p.P hk; rw [mul_comm k]; omega
  let I : ℕ → Mem D → Prop := fun k g =>
    (∀ k' < k, Has g (24 * D.N + k' * p.P) p.P (recInner p q (recScale D q) (X k') (Y k'))) ∧
      ∀ w, (w < 24 * D.N ∨ 24 * D.N + k * p.P ≤ w) →
        (w < 64 * D.N ∨ 64 * D.N + recSpan (2 ^ e2) q.B ≤ w) → g w = f w
  have hstep : ∀ k < p.T, ∀ g, I k g → ∃ g', Steps D κ u (bindVar e "fk" k) (recSlot u 64) g g' ∧
      I (k+1) g' := by
    intro k hk g ⟨g1, g2⟩
    have hkP := hslot k hk
    have hx : Has g (8 * D.N + k * p.P) p.P (X k) := fun t ht => by
      rw [g2 _ (by omega) (by omega)]; exact hX k hk t ht
    have hy : Has g (16 * D.N + k * p.P) p.P (Y k) := fun t ht => by
      rw [g2 _ (by omega) (by omega)]; exact hY k hk t ht
    obtain ⟨g', s', v', o'⟩ := recSlot_run (κ := κ) (u := u) r r2 hM hz hk g (X k) (Y k) hx hy
      (by rw [g2 _ (by omega) (by omega), h60]) (hs k hk) hc
    refine ⟨g', s', fun k' hk' t ht => ?_, fun w hw1 hw2 => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · have := Nat.mul_le_mul_right p.P (show k' + 1 ≤ k by omega)
        rw [Nat.succ_mul] at this
        rw [o' _ (by omega) (by omega)]
        exact g1 k' hk' t ht
      · exact v' t ht
    · have hk1 : (k + 1) * p.P = k * p.P + p.P := by ring
      rw [o' _ (by omega) hw2, g2 _ (by omega) hw2]
  obtain ⟨g, hsg, h1, h2⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fk")
    (sz := "ft") (n := p.T) (I := I) (f := f) (by simp [Size.eval, r.count])
    ⟨fun k' h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ hstep
  refine ⟨g, by simpa [recPointwise] using hsg, fun k hk => h1 k hk, fun w hw1 hw2 => ?_⟩
  have : p.T * p.P = 8 * D.N := by rw [mul_comm]; exact f2
  exact h2 w (by omega) hw2

/-! ## 10. The recursive block schedule -/

/-- The block schedule with the recursive pointwise stage. -/
def recScheduleNodes (u : Units) : List Node :=
  [instr u .sub (ix 60) (ix 60) (ix 60)] ++
  load u 56 ++ [pass u false 0 8] ++ load u 57 ++
  [pass u false 0 16, recPointwise u 64, pass u true 24 8, wipe u 52 (.mul 3 "N"),
   scatter u, reduce3 u, normalize u]

/-- **The recursive schedule computes the scaled fold of the inverse transform** of the inner
products. -/
theorem recScheduleNodes_steps (r : Ready p D e) {e2 : ℕ} {h2 : 2 * 2 ^ D.b ∣ 2 ^ e2}
    {hlt : 2 ^ D.b < 2 ^ e2} {q : Plan} (r2 : Ready q (recDims D e2 h2 hlt) (recEnv e q))
    (hM : 2 ^ e2 = p.M) (hz : 64 * D.N + recSpan (2 ^ e2) q.B ≤ limit D)
    (hc : 2 * (16 * p.T) * q.T ≤ D.K) (f : Mem D) (x y : Vec (ZMod D.q))
    (hx : Has f (56 * D.N) D.N x) (hy : Has f (57 * D.N) D.N y)
    (hshort : ∀ i < D.N, zabs (x i) ≤ 16) :
    ∃ g, Steps D κ u e (recScheduleNodes u) f g ∧
      Has g (52 * D.N) D.N (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) *
        fold3 D.N (spread p (trans p true (fun k => recInner p q (recScale D q)
          (trans p false (chunk p x) k) (trans p false (chunk p y) k)))) i) ∧
      ∀ c, 56 * D.N ≤ c → c < 64 * D.N → c ≠ 60 * D.N → g c = f c := by
  have hlim := r.reserve
  have hN := D.N_pos
  have h8 := r.area
  have hW := r.width
  have e60 : (ix 60).eval κ e = 60 * D.N := by simp [ix, Index.eval, Size.eval, r.n]
  have s0 := Steps.cell (D := D) (κ := κ) (u := u) (a := .sub) (f := f)
    r.k e60 (by omega) e60 (by omega) e60 (by omega) (by intro h; cases h)
  set f0 := Function.update f (60 * D.N) (calcAt D .sub (f (60 * D.N)) (f (60 * D.N))) with hf0
  have f0z : f0 (60 * D.N) = 0 := by rw [hf0, Function.update_self, calcAt, sub_self]
  have f0e : ∀ c, c ≠ 60 * D.N → f0 c = f c := fun c hc => Function.update_of_ne hc _ _
  obtain ⟨f1, s1, g1, i1⟩ := altLoad (κ := κ) (u := u) r (Or.inl rfl) f0 x f0z
    (fun i hi => by rw [f0e _ (by omega)]; exact hx i hi)
  obtain ⟨f2, s2, g2, i2⟩ := altPass (κ := κ) (u := u) r false (src := 0) (dst := 8)
    (by omega) (by omega) rfl rfl (by omega) f1 (chunk p x) (by simpa using g1)
    (by rw [i1 _ (by omega), f0z])
  obtain ⟨f3, s3, g3, i3⟩ := altLoad (κ := κ) (u := u) r (Or.inr rfl) f2 y
    (by rw [i2 _ (by omega) (by omega), i1 _ (by omega), f0z])
    (fun i hi => by rw [i2 _ (by omega) (by omega), i1 _ (by omega), f0e _ (by omega)];
                    exact hy i hi)
  obtain ⟨f4, s4, g4, i4⟩ := altPass (κ := κ) (u := u) r false (src := 0) (dst := 16)
    (by omega) (by omega) rfl rfl (by omega) f3 (chunk p y) (by simpa using g3)
    (by rw [i3 _ (by omega), i2 _ (by omega) (by omega), i1 _ (by omega), f0z])
  have gx : GridHas p f4 (8 * D.N) (trans p false (chunk p x)) := by
    intro k hk t ht
    have := altSlot_bound r hk ht
    rw [i4 _ (by omega) (by omega), i3 _ (by omega)]
    exact g2 k hk t ht
  have hsx : ∀ k < p.T, ∀ i < p.P, zabs (trans p false (chunk p x) k i) ≤ 16 * p.T :=
    fun k _ i _ => altTrans_bound p x (c := 16) (fun i hi => hshort i (by rw [r.size]; exact hi))
      false k i
  obtain ⟨f5, s5, g5, i5⟩ := recPointwise_run (κ := κ) (u := u) r r2 hM hz f4 _ _ gx g4
    (by rw [i4 _ (by omega) (by omega), i3 _ (by omega), i2 _ (by omega) (by omega),
      i1 _ (by omega), f0z]) hsx hc
  obtain ⟨f6, s6, g6, i6⟩ := altPass (κ := κ) (u := u) r true (src := 24) (dst := 8)
    (by omega) (by omega) rfl rfl (by omega) f5 _ g5
    (by rw [i5 _ (by omega) (by omega), i4 _ (by omega) (by omega), i3 _ (by omega),
      i2 _ (by omega) (by omega), i1 _ (by omega), f0z])
  have s7 := altWipe (D := D) (κ := κ) (u := u) (e := e) (b := 52) (sz := .mul 3 "N")
    (n := 3 * D.N) r.k r.n (by simp [Size.eval, r.n]) (by omega) f6
  set f7 := altWiped f6 (52 * D.N) (3 * D.N) with hf7
  have g7 : GridHas p f7 (8 * D.N) (trans p true (fun k => recInner p q (recScale D q)
      (trans p false (chunk p x) k) (trans p false (chunk p y) k))) := by
    intro k hk t ht
    have := altSlot_bound r hk ht
    rw [hf7, altWiped, ite_eq_right (by omega)]
    exact g6 k hk t ht
  obtain ⟨f8, s8, g8, i8⟩ := altScatter (κ := κ) (u := u) r f7 _ g7
    (fun c hc => by rw [hf7, altWiped, ite_eq_left (by omega)])
  obtain ⟨f9, s9, g9, i9⟩ := altReduce3 (κ := κ) (u := u) r f8 _ g8
  obtain ⟨f10, s10, g10, i10⟩ := altNormalizeSteps (κ := κ) (u := u) r f9 _ g9
  refine ⟨f10, ?_, g10, fun c hc hc64 hc60 => ?_⟩
  · unfold recScheduleNodes
    exact Steps.append (Steps.append (Steps.append (Steps.append s0 s1) s2) s3)
      (Steps.cons s4 (Steps.cons s5 (Steps.cons s6 (Steps.cons s7 (Steps.cons s8
        (Steps.cons s9 s10))))))
  · rw [i10 c (by omega), i9 c (by omega) (by omega), i8 c (by omega) (by omega), hf7, altWiped,
      ite_eq_right (by omega), i6 c (by omega) (by omega), i5 c (by omega) (by omega),
      i4 c (by omega) (by omega), i3 c (by omega), i2 c (by omega) (by omega), i1 c (by omega),
      f0e c hc60]

/-- **The recursive block schedule multiplies two ring elements**, the drop-in for
`altSchedule_ring`. -/
theorem recScheduleNodes_ring (r : Ready p D e) {e2 : ℕ} {h2 : 2 * 2 ^ D.b ∣ 2 ^ e2}
    {hlt : 2 ^ D.b < 2 ^ e2} {q : Plan} (r2 : Ready q (recDims D e2 h2 hlt) (recEnv e q))
    (hM : 2 ^ e2 = p.M) (hz : 64 * D.N + recSpan (2 ^ e2) q.B ≤ limit D)
    (hc : 2 * (16 * p.T) * q.T ≤ D.K) (f : Mem D) (x y : Rg D)
    (hx : Has f (56 * D.N) D.N (Schoolbook.coeff x)) (hy : Has f (57 * D.N) D.N (Schoolbook.coeff y))
    (hshort : cnorm x ≤ 16) :
    ∃ g, Steps D κ u e (recScheduleNodes u) f g ∧
      Has g (52 * D.N) D.N (Schoolbook.coeff (x * y)) ∧
      ∀ c, 56 * D.N ≤ c → c < 64 * D.N → c ≠ 60 * D.N → g c = f c := by
  obtain ⟨g, hs, hg, hf⟩ := recScheduleNodes_steps (κ := κ) (u := u) r r2 hM hz hc f _ _ hx hy
    (fun i hi => by
      rw [Schoolbook.coeff, dite_eq_left hi]
      exact (zabs_coeffs_le_cnorm _ _).trans hshort)
  have hMq : p.M = q.B * q.m := by rw [← hM]; exact r2.size
  exact ⟨g, hs, fun i hi => (hg i hi).trans (recRoute_coeff D p q r.size hMq x y hi), hf⟩

/-! ## 11. Lowering, and the drop-in for `altBlockCols` -/

section Run
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {S : ℕ} {H : Handler m}

/-- **The recursive block product runs in the encryption circuit**, the drop-in for
`altSchedule_run`. -/
theorem recSchedule_run {D : Dims} {κ : ℕ} {u : Units} {e : Env} {p : Plan}
    (hH0 : H.coins 0 = pure []) (hu : altUnitsGood D u) (r : Ready p D e) {e2 : ℕ}
    {h2 : 2 * 2 ^ D.b ∣ 2 ^ e2} {hlt : 2 ^ D.b < 2 ^ e2} {q : Plan}
    (r2 : Ready q (recDims D e2 h2 hlt) (recEnv e q))
    (hM : 2 ^ e2 = p.M) (hz : 64 * D.N + recSpan (2 ^ e2) q.B ≤ limit D)
    (hc : 2 * (16 * p.T) * q.T ≤ D.K) (f : Mem D)
    (x y : Rg D) (hx : Has f (56 * D.N) D.N (Schoolbook.coeff x))
    (hy : Has f (57 * D.N) D.N (Schoolbook.coeff y)) (hshort : cnorm x ≤ 16)
    (s : Store) (σ : RB → ℕ → Rg D) (hr : Rep D κ s (Function.update σ .x1 (Schoolbook.pack D f))) :
    ∃ s' g, (Node.runAll (explutCircuit S) κ H (recScheduleNodes u) e s : m Store) = pure s' ∧
      Rep D κ s' (Function.update σ .x1 (Schoolbook.pack D g)) ∧
      Has g (52 * D.N) D.N (Schoolbook.coeff (x * y)) ∧
      (∀ c, 56 * D.N ≤ c → c < 64 * D.N → c ≠ 60 * D.N → g c = f c) ∧
      ∀ z, (∀ b : RB, b.name ≠ z) → s'.lookup z = s.lookup z := by
  obtain ⟨g, hs, hg, hf⟩ := recScheduleNodes_ring (κ := κ) (u := u) r r2 hM hz hc f x y hx hy
    hshort
  obtain ⟨s', e', r', l'⟩ := altLower (S := S) (H := H) hH0 hu hs s σ hr
  exact ⟨s', g, e', r', hg, hf, l'⟩

def recBlockCols (u : Units) (sz : Size) (bx bo : RB) (i j : Index) : Node :=
  .loop "col" sz (.seq (([.copy ⟨RB.x1.name, ix 56⟩ ⟨bx.name, ⟨0, []⟩⟩ "N",
      .copy ⟨RB.x1.name, ix 57⟩ ⟨RB.mpk.name, i⟩ "N"] ++ recScheduleNodes u) ++
    [.copy ⟨bo.name, ⟨0, [("col", "N")]⟩⟩ ⟨RB.x1.name, ix 52⟩ "N",
     Schoolbook.CoeffZip.ringNode false bo .mpk bo ⟨0, [("col", "N")]⟩ j ⟨0, [("col", "N")]⟩]))

set_option maxHeartbeats 1600000 in
theorem recOut_blockCols {D : Dims} {κ : ℕ} {u : Units} {p : Plan} {env : String → ℕ}
    {s : Store} {σ : RB → ℕ → Rg D} {sz : Size} {n o : ℕ} {bx bo : RB} {i j : Index}
    (hH0 : H.coins 0 = pure []) (hu : altUnitsGood D u)
    (hready : ∀ c, Ready p D (bindVar env "col" c)) {e2 : ℕ} {h2 : 2 * 2 ^ D.b ∣ 2 ^ e2}
    {hlt : 2 ^ D.b < 2 ^ e2} {q : Plan}
    (hready2 : ∀ c, Ready q (recDims D e2 h2 hlt) (recEnv (bindVar env "col" c) q))
    (hM : 2 ^ e2 = p.M) (hz : 64 * D.N + recSpan (2 ^ e2) q.B ≤ limit D)
    (hcT : 2 * (16 * p.T) * q.T ≤ D.K)
    (x mp : ℕ → Rg D) (hsx : cnorm (x 0) ≤ 16) (hr : Rep D κ s σ)
    (hn : sz.eval κ env = n) (hN : env "N" = D.N) (_hK : env "K" = D.K)
    (hi : ∀ c, i.eval κ (bindVar env "col" c) = (o + c) * D.N)
    (hj : ∀ c u, j.eval κ (bindVar (bindVar env "col" c) "zi" u) = (o + (n + c)) * D.N)
    (hb : o + 2 * n ≤ RB.mpk.len D κ) (ho : n ≤ bo.len D κ)
    (hl : 1 ≤ bx.len D κ) (hxb : bx ≠ bo) (hmb : RB.mpk ≠ bo)
    (hxs : bx ≠ .x1) (hos : bo ≠ .x1)
    (hx : σ bx 0 = x 0) (h1 : x 1 = 1) (hm : σ .mpk = mp) :
    ∃ w, Out D κ S H (recBlockCols u sz bx bo i j) env s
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
  unfold recBlockCols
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
  obtain ⟨s3, g3, e3, r3, h3, -, l3⟩ := recSchedule_run (S := S) (H := H) hH0 hu r (hready2 c)
    hM hz hcT f (x 0) (mp (o + c)) hfx hfy hsx s2 σ2 hr2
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
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
            ite_eq_left ⟨by omega, by omega⟩]
        · rw [ite_eq_left ⟨le_rfl, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, Nat.sub_zero, hv]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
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



end Run

/-! ## 12. The two plans on `dims S κ` -/

/-- The inner degree exponent: `2^recE2 S κ = M` of `altPlan S κ`. -/
def recE2 (S κ : ℕ) : ℕ :=
  Dim.addr S + 2 + Nat.clog 2 (κ + 1) + Nat.clog 2 (Nat.clog 2 (κ + 1) + 1)

theorem recE2_M (S κ : ℕ) : 2 ^ recE2 S κ = (altPlan S κ).M := by
  simp only [recE2, Plan.M, Plan.m, Plan.B, altPlan]
  rw [← pow_add, ← pow_succ']
  congr 1
  omega

theorem recE2_h2 (S κ : ℕ) : 2 * 2 ^ (Dim.dims S κ).b ∣ 2 ^ recE2 S κ := by
  show 2 * 2 ^ Dim.addr S ∣ _
  rw [← pow_succ']
  exact pow_dvd_pow 2 (by unfold recE2; omega)

theorem recE2_hlt (S κ : ℕ) : 2 ^ (Dim.dims S κ).b < 2 ^ recE2 S κ :=
  Nat.pow_lt_pow_right (by decide) (by show Dim.addr S < _; unfold recE2; omega)

/-- The inner dimension record on `dims S κ`. -/
abbrev recD (S κ : ℕ) : Dims :=
  recDims (Dim.dims S κ) (recE2 S κ) (recE2_h2 S κ) (recE2_hlt S κ)

/-- The inner region `[64N, 64N + (61 + 12B′)M)` fits in `x1`. -/
theorem recPlan_hz (S κ : ℕ) :
    64 * (Dim.dims S κ).N + recSpan (2 ^ recE2 S κ) (recPlan S κ).B ≤ limit (Dim.dims S κ) := by
  rw [recE2_M]
  have hM : (altPlan S κ).M ≤ 2 * (Dim.dims S κ).N := by
    rw [altPlan_size]
    unfold Plan.M
    have := Nat.mul_le_mul_right (altPlan S κ).m (altPlan S κ).B_pos
    omega
  have := altK_ge S κ
  have h186 : 186 ≤ (Dim.dims S κ).K := by omega
  have hh := Nat.mul_le_mul_right (Dim.dims S κ).N h186
  have hB := recPlan_short_inner S κ
  rw [Plan.T] at hB
  have h24 : 24 * (recPlan S κ).B ≤ (Dim.dims S κ).K := by omega
  have hscratch : (recPlan S κ).B * (12 * (altPlan S κ).M) ≤
      (Dim.dims S κ).K * (Dim.dims S κ).N := by
    calc
      _ ≤ (recPlan S κ).B * (12 * (2 * (Dim.dims S κ).N)) := by gcongr
      _ = 24 * (recPlan S κ).B * (Dim.dims S κ).N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h24
  unfold limit recSpan
  rw [mul_assoc 2]
  omega

theorem recPlan_hc (S κ : ℕ) :
    2 * (16 * (altPlan S κ).T) * (recPlan S κ).T ≤ (Dim.dims S κ).K := by
  have := recPlan_short S κ
  calc 2 * (16 * (altPlan S κ).T) * (recPlan S κ).T
      = 32 * (altPlan S κ).T * (recPlan S κ).T := by ring
    _ ≤ _ := this

/-- `Ready` for the inner plan, from the renamed sizes `gK gN gfb gfm gfa gfp gft gflg`. -/
theorem recReady (S κ : ℕ) (e : Env) (hk : e "gK" = (Dim.dims S κ).K)
    (hn : e "gN" = (altPlan S κ).M) (hb : e "gfb" = (recPlan S κ).B)
    (hm : e "gfm" = (recPlan S κ).m) (ha : e "gfa" = (recPlan S κ).M)
    (hp : e "gfp" = (recPlan S κ).P) (ht : e "gft" = (recPlan S κ).T)
    (hl : e "gflg" = (recPlan S κ).l + 1) :
    Ready (recPlan S κ) (recD S κ) (recEnv e (recPlan S κ)) where
  size := by
    show 2 ^ recE2 S κ = _
    rw [recE2_M]
    exact recPlan_size S κ
  reserve := by
    show 64 * 2 ^ recE2 S κ ≤ 2 * (Dim.dims S κ).K * 2 ^ recE2 S κ
    have := altK_ge S κ
    have h32 : 32 ≤ (Dim.dims S κ).K := by omega
    have := Nat.mul_le_mul_right (2 ^ recE2 S κ) h32
    rw [mul_assoc]
    omega
  short := recPlan_short_inner S κ
  k := hk
  n := by
    show e "gN" = 2 ^ recE2 S κ
    rw [hn, recE2_M]
  b := hb
  m := hm
  aux := ha
  period := hp
  count := ht
  shift := rfl
  power := hl

section RunDims
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {H : Handler m}

/-- **The recursive block columns on `dims S κ`.** The conclusion of `altOut_blockCols` (and of
`Schoolbook.out_columns true`) for `recBlockCols`, from the size equations of both plans. -/
theorem recOut_blockCols_dims {S κ : ℕ} {u : Units} {env : String → ℕ}
    {s : Store} {σ : RB → ℕ → Rg (Dim.dims S κ)} {sz : Size} {n o : ℕ} {bx bo : RB}
    {i j : Index} (hH0 : H.coins 0 = pure []) (hu : altUnitsGood (Dim.dims S κ) u)
    (hK : env "K" = (Dim.dims S κ).K) (hN : env "N" = (Dim.dims S κ).N)
    (hb : env "fb" = (altPlan S κ).B) (hm : env "fm" = (altPlan S κ).m)
    (ha : env "fa" = (altPlan S κ).M) (hp : env "fp" = (altPlan S κ).P)
    (ht : env "ft" = (altPlan S κ).T) (hs : env "fs" = (altPlan S κ).step)
    (hl : env "flg" = (altPlan S κ).l + 1)
    (gk : env "gK" = (Dim.dims S κ).K) (gn : env "gN" = (altPlan S κ).M)
    (gb : env "gfb" = (recPlan S κ).B) (gm : env "gfm" = (recPlan S κ).m)
    (ga : env "gfa" = (recPlan S κ).M) (gp : env "gfp" = (recPlan S κ).P)
    (gt : env "gft" = (recPlan S κ).T)
    (gl : env "gflg" = (recPlan S κ).l + 1)
    (x mp : ℕ → Rg (Dim.dims S κ)) (hsx : cnorm (x 0) ≤ 16) (hr : Rep (Dim.dims S κ) κ s σ)
    (hn : sz.eval κ env = n)
    (hi : ∀ c, i.eval κ (bindVar env "col" c) = (o + c) * (Dim.dims S κ).N)
    (hj : ∀ c u, j.eval κ (bindVar (bindVar env "col" c) "zi" u) = (o + (n + c)) *
      (Dim.dims S κ).N)
    (hbm : o + 2 * n ≤ RB.mpk.len (Dim.dims S κ) κ) (ho : n ≤ bo.len (Dim.dims S κ) κ)
    (hlb : 1 ≤ bx.len (Dim.dims S κ) κ) (hxb : bx ≠ bo) (hmb : RB.mpk ≠ bo)
    (hxs : bx ≠ .x1) (hos : bo ≠ .x1)
    (hx : σ bx 0 = x 0) (h1 : x 1 = 1) (hmp : σ .mpk = mp) :
    ∃ w, Out (Dim.dims S κ) κ S H (recBlockCols u sz bx bo i j) env s
      (Function.update (Function.update σ .x1 w) bo
        (upd (σ bo) 0 n (vecMatF (Dim.dims S κ) mp 2 n x o))) :=
  recOut_blockCols (S := S) (H := H) hH0 hu
    (fun c => (altReady S κ env hK hN hb hm ha hp ht hs hl).of_bind "col" c (by decide))
    (fun c => recReady S κ (bindVar env "col" c) (by simp [bindVar, gk]) (by simp [bindVar, gn])
      (by simp [bindVar, gb]) (by simp [bindVar, gm]) (by simp [bindVar, ga])
      (by simp [bindVar, gp]) (by simp [bindVar, gt])
      (by simp [bindVar, gl]))
    (recE2_M S κ) (recPlan_hz S κ) (recPlan_hc S κ) x mp hsx hr hn hN hK hi hj hbm ho hlb hxb
    hmb hxs hos hx h1 hmp

end RunDims

/-! ## 13. Work of the scalar product grid -/

/-- Exact ratio of grid sizes, including the full inner transform length. -/
theorem recGrid_ratio (p q : Plan) (hm : p.M = q.B * q.m) :
    q.B * (q.T * q.P ^ 2) = 8 * p.P ^ 2 := by
  unfold Plan.P
  rw [hm, Plan.T, Plan.M]
  ring

theorem recPlan_m (S κ : ℕ) :
    (recPlan S κ).m = (altPlan S κ).B * 2 ^ (Dim.addr S + 2) := by
  have := recClog_le (Nat.clog 2 (κ + 1))
  simp only [Plan.m, Plan.B, recPlan, altPlan, ← pow_add]
  congr 1
  omega

/-- At every fixed width, the LogMul calls in the CD products across all attribute
rounds cost Θ(κ^8 log^6 κ). A stride-sized tape move per inner grid point also
has this order. The statement separates these terms from the rest of Enc. -/
theorem recGrid_rate (S : ℕ) :
    let calls := fun κ => κ * CD (dims S κ) * (altPlan S κ).T *
      (recPlan S κ).T * (recPlan S κ).P ^ 2
    let K := fun κ => (dims S κ).K
    IsTheta calls ⟨7, 4⟩ ∧
    IsTheta (fun κ => calls κ * (K κ * (Nat.clog 2 (K κ) + 1))) ⟨8, 6⟩ ∧
    IsTheta (fun κ => calls κ * ((recPlan S κ).B * K κ)) ⟨8, 6⟩ := by
  intro calls K
  have hc (c : ℕ) (h : 0 < c) := IsTheta.const h
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h4 := hc 4 (by decide)
  have hu := IsTheta.kappa.add h1
  have hl := hu.clog (by decide)
  have hB : IsTheta (fun κ => (altPlan S κ).B) ⟨1, 0⟩ := hu.two_pow_clog
  have hB' : IsTheta (fun κ => (recPlan S κ).B) ⟨0, 1⟩ := (hl.add h1).two_pow_clog
  have hm : IsTheta (fun κ => (recPlan S κ).m) ⟨1, 0⟩ :=
    (hB.mul (hc (2 ^ (Dim.addr S + 2)) (by positivity))).congr fun κ => (recPlan_m S κ).symm
  have ha := hc (Dim.addr S + 16) (by omega)
  have hk : IsTheta K ⟨1, 1⟩ :=
    (hc 8 (by decide)).mul ((ha.mul hu).mul (ha.add (h4.mul hl)))
  have hcd := (((hc 8 (by decide)).mul hk).mul hk).mul hk
  have hg : IsTheta calls ⟨7, 4⟩ :=
    (((IsTheta.kappa.mul hcd).mul (h2.mul hB)).mul (h2.mul hB')).mul
      ((h2.mul (h2.mul hm)).pow 2)
  exact ⟨hg, hg.mul (hk.mul ((hk.clog (by decide)).add h1)), hg.mul (hB'.mul hk)⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
