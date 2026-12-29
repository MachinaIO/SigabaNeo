import PE.ExpLUT.RunBlockStripes

/-!
# Recursive auxiliary multiplication

A positive-exponent radix-two transform with materialized rows. The forward
pass reads frequencies in reverse cyclic order to match the block plan.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.CoeffFFT
open SigabaNeo SigabaNeo.Lattices Cslib Dim Finset

variable {R : Type*} [CommRing R] (p : Plan)

/-- Keep an actual array at a sharing boundary. Only read the fallback outside it. -/
def tab {A : Type*} (n : ℕ) (fallback : A) (f : ℕ → A) : ℕ → A :=
  let a := Vector.ofFn (fun i : Fin n => f i)
  fun i => if h : i < n then a[i] else fallback

theorem tab_at {A : Type*} {n i : ℕ} (a : A) (f : ℕ → A) (hi : i < n) :
    tab n a f i = f i := by simp [tab, hi]

def bank (n : ℕ) (x : ℕ → Vec R) :=
  tab n (fun _ => 0) (fun j => tab p.P 0 (x j))

theorem view_bank {n k : ℕ} (x : ℕ → Vec R) (hk : k < n) :
    view p (bank p n x k) = view p (x k) := by
  rw [bank, tab_at _ _ hk, view, view, embed, embed]
  exact sum_congr rfl fun i hi => by rw [tab_at _ _ (mem_range.mp hi)]

def fft : ℕ → ℕ → (ℕ → Vec R) → ℕ → Vec R
  | 0, _, x => bank p 1 x
  | h+1, a, x =>
    let e := fft h (a*2) (fun i => x (i*2))
    let o := fft h (a*2) (fun i => x (i*2+1))
    bank p (2^(h+1)) fun k i =>
      e (k % 2^h) i + rotate p false (a*k) (o (k % 2^h)) i

theorem root_mod {A : Type*} [CommRing A] {z : A} {n : ℕ} (hz : z^n = 1) (k : ℕ) :
    z^(k%n) = z^k := by
  conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, hz, one_pow, mul_one]

theorem fft_view (h a : ℕ) (ha : a * 2^h = p.T) (x : ℕ → Vec R) {k : ℕ}
    (hk : k < 2^h) :
    view p (fft p h a x k) = ∑ i ∈ range (2^h),
      (root p : Negacyclic R p.M) ^ (a*k*i) * view p (x i) := by
  induction h generalizing a x k with
  | zero =>
    rw [pow_zero] at hk
    have : k = 0 := by omega
    subst k
    rw [fft, view_bank _ _ hk]
    simp
  | succ h ih =>
    have ha' : a * 2 * 2^h = p.T := by rw [mul_assoc, ← pow_succ', ha]
    have hm := Nat.mod_lt k (Nat.two_pow_pos h)
    have hrot : a*k ≤ p.T := ha ▸ Nat.mul_le_mul_left a hk.le
    have hz : ((root p : Negacyclic R p.M)^(a*2))^(2^h) = 1 := by
      rw [← pow_mul, ha', altRoot_T]
    have he (i : ℕ) : (root p : Negacyclic R p.M)^(a*2*(k%2^h)*i) =
        root p ^ (a*k*(i*2)) := by
      rw [pow_mul, pow_mul, root_mod hz, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [fft, view_bank _ _ hk, view, altEmbed_add, ← view, ← view,
      altRotate p false hrot, ih _ ha' _ hm, ih _ ha' _ hm, mul_sum, ← sum_add_distrib]
    conv_rhs => rw [pow_succ, altSumBlocks]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_succ, sum_range_one, Nat.add_zero, he]
    simp only [altRho, Bool.false_eq_true, ite_false]
    simp only [Nat.add_zero]
    rw [← mul_assoc (root p ^ (a*k)), ← pow_add, show a*k + a*k*(i*2) = a*k*(i*2+1) by ring]

def pass (inv : Bool) (x : ℕ → Vec R) : ℕ → Vec R :=
  let z := fft p (p.l+1) 1 x
  fun k => z (if inv then k else (p.T-k)%p.T)

theorem pass_view (inv : Bool) (x : ℕ → Vec R) {k : ℕ} (hk : k < p.T) :
    view p (pass p inv x k) = view p (trans p inv x k) := by
  have ht : 1 * 2^(p.l+1) = p.T := by rw [one_mul, p.T_eq]
  have hh : (if inv then k else (p.T-k)%p.T) < 2^(p.l+1) := by
    rw [← p.T_eq]
    split
    · exact hk
    · exact Nat.mod_lt _ p.T_pos
  rw [pass, fft_view p _ _ ht _ hh, ← p.T_eq, altTrans p inv x hk.le]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [one_mul]
  cases inv
  · simp only [altRho, Bool.false_eq_true, ite_false]
    rw [pow_mul, root_mod (altRoot_T p), ← pow_mul, ← pow_mul]
    congr 1
    apply altPowEq p (c := k) (d := i)
    zify [hk.le, hi.le]
    ring
  · simp only [altRho, ite_true]
    rw [← pow_mul]
    congr 1
    apply altPowEq p (c := p.T) (d := k+i)
    zify [hk.le, hi.le]
    ring


/-- For even k, the two inverse rows separated by B have the same weight. -/
theorem even_weight (s k : ℕ) (hs : s < p.B) (hk : k < p.T) (he : k % 2 = 0) :
    (altRho p true s : Negacyclic R p.M) ^ (p.T-k) =
      altRho p true (p.B+s) ^ (p.T-k) := by
  have ht : p.T = 2*p.B := rfl
  have h : p.T-s = (p.T-(p.B+s)) + p.B := by omega
  have hd : p.T-k = 2*((p.T-k)/2) := by omega
  simp only [altRho, ite_true]
  rw [h, pow_add, mul_pow]
  have e : ((root p : Negacyclic R p.M)^p.B)^(p.T-k) = 1 := by
    rw [altRoot_B, hd, pow_mul]
    simp
  rw [e, mul_one]

/-- Agreement on the odd frequencies suffices after subtracting opposite rows. -/
theorem odd_pass (f g : ℕ → Vec R)
    (h : ∀ k < p.T, k%2 ≠ 0 → view p (f k) = view p (g k))
    {s : ℕ} (hs : s < p.B) :
    view p (pass p true f s) - view p (pass p true f (p.B+s)) =
    view p (trans p true g s) - view p (trans p true g (p.B+s)) := by
  have ht : p.T = 2*p.B := rfl
  have h1 : s < p.T := by omega
  have h2 : p.B+s < p.T := by omega
  rw [pass_view p true _ h1, pass_view p true _ h2, altTrans p true _ h1.le,
    altTrans p true _ h2.le, altTrans p true _ h1.le, altTrans p true _ h2.le,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  by_cases he : k%2 = 0
  · rw [even_weight p s k hs (mem_range.mp hk) he, sub_self, sub_self]
  · rw [h k (mem_range.mp hk) he]

theorem paired (v w : ℕ → Vec R)
    (h : ∀ s < p.B, view p (v s) - view p (v (p.B+s)) =
      view p (w s) - view p (w (p.B+s)))
    {s t : ℕ} (hs : s < p.B) (ht : t < p.M) :
    diff p (v s) t - diff p (v (p.B+s)) t =
    diff p (w s) t - diff p (w (p.B+s)) t := by
  have hc (x : Vec R) : (view p x).coeffs ⟨t,ht⟩ = diff p x t := by
    rw [← Stripes.folded, altCoeff _ _ _ (by omega), ite_eq_left ht, ite_eq_right (by omega), sub_zero]
  have e := congrArg (fun z : Negacyclic R p.M => z.coeffs ⟨t,ht⟩) (h s hs)
  simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, hc] using e


/-- An index meets at most two blocks. Each half-block has a unique owner. -/
def lookup (v : ℕ → Vec R) (base k : ℕ) : R :=
  if k/p.m < p.T then diff p (v (k/p.m)) (base+k%p.m) else 0

def gather (v : ℕ → Vec R) (k : ℕ) : R :=
  lookup p v 0 k + if p.m ≤ k then lookup p v p.m (k-p.m) else 0

theorem lookup_eq (v : ℕ → Vec R) (base k : ℕ) :
    (∑ s ∈ range p.T, ∑ t ∈ range p.m,
      if s*p.m + t = k then diff p (v s) (base+t) else 0) = lookup p v base k := by
  have uniq (s t : ℕ) (ht : t < p.m) (he : s*p.m+t = k) : k/p.m = s ∧ k%p.m = t := by
    rw [← he, mul_comm, Nat.mul_add_div p.m_pos, Nat.div_eq_of_lt ht, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht, add_zero]
    exact ⟨rfl, rfl⟩
  unfold lookup
  split
  · rename_i hs
    rw [sum_eq_single_of_mem _ (mem_range.mpr hs) (fun s _ hn => ?_)]
    · rw [sum_eq_single_of_mem _ (mem_range.mpr (Nat.mod_lt k p.m_pos)) (fun t ht hn =>
        ite_eq_right (fun e => hn (uniq _ _ (mem_range.mp ht) e).2.symm)),
        ite_eq_left (Nat.div_add_mod' _ _)]
    · exact sum_eq_zero fun t ht =>
        ite_eq_right (fun e => hn (uniq _ _ (mem_range.mp ht) e).1.symm)
  · rename_i hs
    refine sum_eq_zero fun s h => sum_eq_zero fun t ht => ite_eq_right fun e => hs ?_
    rw [(uniq _ _ (mem_range.mp ht) e).1]
    exact mem_range.mp h

theorem gather_eq (v : ℕ → Vec R) : gather p v = spread p v := by
  funext k
  unfold spread gather
  simp only [Plan.M, two_mul, sum_range_add, sum_add_distrib]
  rw [← lookup_eq, ← lookup_eq]
  congr 1
  · simp only [zero_add]
  · split
    · rename_i h
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      simp only [show s*p.m+t = k-p.m ↔ s*p.m+(p.m+t) = k by omega]
    · exact (sum_eq_zero fun s _ => sum_eq_zero fun t _ => ite_eq_right (by omega)).symm

theorem scatter {n : ℕ} (hn : n = p.B*p.m) (v : ℕ → Vec R) :
    embed n n (fold3 n (gather p v)) =
      ∑ s ∈ range p.B, ∑ t ∈ range p.M,
        (diff p (v s) t - diff p (v (p.B+s)) t) •
          (monoX n : Negacyclic R n) ^ (s*p.m+t) := by
  have hb (s t : ℕ) (hs : s < p.T) (ht : t < p.M) : s*p.m+t < 3*n := by
    have h := Nat.mul_le_mul_right p.m (show s+1 ≤ 2*p.B from hs)
    rw [Nat.succ_mul, mul_assoc] at h
    have := Nat.le_mul_of_pos_left p.m p.B_pos
    rw [Plan.M] at ht
    omega
  rw [gather_eq, altFold3, embed]
  simp only [spread, sum_smul, ite_smul, zero_smul]
  rw [sum_comm]
  have step (s : ℕ) (hs : s ∈ range p.T) :
      (∑ k ∈ range (3*n), ∑ t ∈ range p.M,
        if s*p.m+t = k then diff p (v s) t • (monoX n : Negacyclic R n)^k else 0) =
      ∑ t ∈ range p.M, diff p (v s) t • (monoX n : Negacyclic R n)^(s*p.m+t) := by
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (hb _ _ (mem_range.mp hs) (mem_range.mp ht)))]
  rw [sum_congr rfl step, Plan.T, two_mul, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [add_mul, ← hn, add_assoc, pow_add (monoX n : Negacyclic R n) n,
    monoX_pow_n, neg_one_mul, smul_neg, sub_smul, sub_eq_add_neg]

variable (D : Dims)

/-- One level, with a supplied product of length M. -/
def level (mul : Mem D → Mem D → Mem D) (n : ℕ) (x y : Mem D) : Mem D :=
  let u := pass p false (chunk p x)
  let v := pass p false (chunk p y)
  let f := bank p p.T fun k =>
    if k%2 = 0 then fun _ => 0 else
      let z := mul (tab p.M 0 (diff p (u k))) (tab p.M 0 (diff p (v k)))
      fun i => if i < p.M then z i else 0
  let w := pass p true f
  tab n 0 fun i => ((2 : ZMod D.q) ^ (D.K-1)) ^ (p.l+1) * fold3 n (gather p w) i

theorem tab_embed (n : ℕ) (x : Vec R) : embed n n (tab n 0 x) = embed n n x := by
  unfold embed
  exact sum_congr rfl fun i hi => by rw [tab_at _ _ (mem_range.mp hi)]

theorem level_correct {n : ℕ} (hn : n = p.B*p.m) (mul : Mem D → Mem D → Mem D)
    (x y : Mem D)
    (hm : ∀ k < p.T, k%2 ≠ 0 →
      let u := tab p.M 0 (diff p (pass p false (chunk p x) k))
      let v := tab p.M 0 (diff p (pass p false (chunk p y) k))
      embed p.M p.M (mul u v) = embed p.M p.M u * embed p.M p.M v) :
    embed n n (level p D mul n x y) = embed n n x * embed n n y := by
  let u := pass p false (chunk p x)
  let v := pass p false (chunk p y)
  let f := bank p p.T fun k =>
    if k%2 = 0 then fun _ => 0 else
      let z := mul (tab p.M 0 (diff p (u k))) (tab p.M 0 (diff p (v k)))
      fun i => if i < p.M then z i else 0
  have hf (k : ℕ) (hk : k < p.T) (he : k%2 ≠ 0) :
      view p (f k) = view p (freq p x y k) := by
    have pad (z : Mem D) :
        view p (fun i => if i < p.M then z i else 0) = embed p.M p.M z := by
      rw [← Stripes.folded, embed, embed]
      refine sum_congr rfl fun i hi => ?_
      rw [diff, ite_eq_left (mem_range.mp hi), ite_eq_right (by omega), sub_zero]
    dsimp only [f, u, v]
    have h := hm k hk he
    dsimp only at h
    rw [view_bank _ _ hk, ite_eq_right he, pad, h, tab_embed, tab_embed,
      Stripes.folded, Stripes.folded, pass_view _ _ _ hk, pass_view _ _ _ hk, freq, altCyclic]
  have e : embed n n (fold3 n (gather p (pass p true f))) =
      embed n n (fold3 n (spread p (result p x y))) := by
    rw [← gather_eq, scatter p hn, scatter p hn]
    refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    rw [paired p _ (result p x y) (fun _ hs' => odd_pass p f _ hf hs')
      (mem_range.mp hs) (mem_range.mp ht)]
  change embed n n (tab n 0 (fun i => ((2 : ZMod D.q) ^ (D.K-1)) ^ (p.l+1) *
    fold3 n (gather p (pass p true f)) i)) = _
  rw [tab_embed, altEmbed_mul_left, e, altRoute p hn, mul_assoc, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul (ZMod D.q), smul_smul, altNormalize, one_smul]



/-- b successive low-bit tests, each requiring one double and a masked add. -/
def bits : ℕ → ℕ → R → R
  | 0, _, _ => 0
  | b+1, a, y => (if a%2 = 0 then 0 else y) + bits b (a/2) (y+y)

theorem bits_eq (b a : ℕ) (y : R) (ha : a < 2^b) : bits b a y = a*y := by
  induction b generalizing a y with
  | zero =>
    rw [pow_zero] at ha
    have : a = 0 := by omega
    simp [bits, this]
  | succ b ih =>
    rw [pow_succ] at ha
    rw [bits, ih _ _ (by omega)]
    have e : (a : R) = (a%2 : ℕ) + (2:R) * (a/2 : ℕ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div a 2).symm
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;> simp [h] <;> ring

def scalar (b : ℕ) (x y : ZMod D.q) :=
  bits b (min x.val (D.q-x.val)) (if x.val ≤ D.q-x.val then y else -y)

theorem scalar_eq (b : ℕ) (x y : ZMod D.q) (hx : zabs x < 2^b) :
    scalar D b x y = x*y := by
  rw [zabs, ZMod.valMinAbs_natAbs_eq_min] at hx
  rw [scalar, bits_eq _ _ _ hx]
  split
  · rename_i h
    rw [min_eq_left h, ZMod.natCast_zmod_val]
  · rename_i h
    rw [min_eq_right (by omega), Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self,
      ZMod.natCast_zmod_val, zero_sub, neg_mul_neg]

/-- Used only for lengths at most eight. -/
def leaf (n b : ℕ) (x y : Mem D) : Mem D :=
  let c := tab (2*n) 0 fun k => ∑ i ∈ range n, ∑ j ∈ range n,
    if i+j = k then scalar D b (x i) (y j) else 0
  tab n 0 fun k => c k - c (n+k)

theorem leaf_eq (n b : ℕ) (x y : Mem D) (hx : ∀ i < n, zabs (x i) < 2^b) :
    embed n n (leaf D n b x y) = embed n n x * embed n n y := by
  let c := fun k => ∑ i ∈ range n, ∑ j ∈ range n,
    if i+j = k then scalar D b (x i) (y j) else 0
  have step : embed n n (leaf D n b x y) = embed n (2*n) c := by
    apply Negacyclic.ext
    funext i
    have hi := i.isLt
    rw [altCoeff _ _ _ (by omega), altCoeff _ _ _ le_rfl, ite_eq_left hi,
      ite_eq_right (by omega), sub_zero, ite_eq_left (by omega), ite_eq_left (by omega),
      leaf, tab_at _ _ hi, tab_at _ _ (by omega), tab_at _ _ (by omega)]
  rw [step, embed, embed, embed, sum_mul_sum]
  simp only [c, sum_smul, ite_smul, zero_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega)), scalar_eq _ _ _ _ (hx i hi),
    smul_mul_smul_comm, pow_add]

/-- One extra sign bit for folding the two halves, plus log₂ T for summation. -/
theorem short_child {b k : ℕ} (hk : k < p.T) (x : Mem D)
    (hx : ∀ i < p.B*p.m, zabs (x i) < 2^b) (i : ℕ) (hi : i < p.M) :
    zabs (tab p.M 0 (diff p (pass p false (chunk p x) k)) i) < 2^(b+(p.l+2)) := by
  have e := pass_view p false (chunk p x) hk
  rw [← Stripes.folded, ← Stripes.folded] at e
  have h := congrArg (fun z : Negacyclic (ZMod D.q) p.M => z.coeffs ⟨i,hi⟩) e
  rw [altCoeff _ _ _ (by omega), altCoeff _ _ _ (by omega), ite_eq_left hi, ite_eq_left hi,
    ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, sub_zero] at h
  rw [tab_at _ _ hi, h, diff, sub_eq_add_neg]
  apply (zabs_add_le _ _).trans_lt
  rw [zabs_neg]
  have h0 := altTrans_bound p x (c := 2^b-1) (fun j hj => Nat.le_sub_one_of_lt (hx j hj)) false k
  have hh := Nat.mul_lt_mul_of_pos_right (show 2^b-1 < 2^b from Nat.sub_lt
    (Nat.two_pow_pos _) (by decide)) p.T_pos
  rw [pow_add, pow_succ 2 (p.l+1), ← p.T_eq, ← mul_assoc]
  have := h0 i
  have := h0 (p.M+i)
  change zabs (trans p false (chunk p x) k i) + zabs (trans p false (chunk p x) k (p.M+i)) < _
  omega

def plan (r : ℕ) : Plan := ⟨r/2, 2^(r-2*(r/2)), by positivity⟩
def nextExp (r : ℕ) := r - r/2 + 1

theorem plan_size (r : ℕ) : 2^r = (plan r).B * (plan r).m := by
  simp only [Plan.m, Plan.B, plan, ← pow_add]
  congr 1
  omega

theorem child_size (r : ℕ) : (plan r).M = 2^(nextExp r) := by
  simp only [Plan.M, Plan.m, Plan.B, plan, ← pow_add, ← pow_succ']
  congr 1
  unfold nextExp
  omega

/-- r is the logarithm of the length. b bounds the signed left input only. -/
def product (r b : ℕ) (x y : Mem D) : Mem D :=
  if _h : r ≤ 3 then leaf D (2^r) b x y else
    level (plan r) D (product (nextExp r) (b+((plan r).l+2))) (2^r) x y
termination_by r
decreasing_by unfold nextExp; omega

theorem product_eq (r b : ℕ) (x y : Mem D) (hx : ∀ i < 2^r, zabs (x i) < 2^b) :
    embed (2^r) (2^r) (product D r b x y) =
    embed (2^r) (2^r) x * embed (2^r) (2^r) y := by
  induction r using Nat.strong_induction_on generalizing b x y with
  | ind r ih =>
    rw [product]
    split
    · exact leaf_eq D _ _ x y hx
    · refine level_correct _ _ (plan_size r) _ _ _ ?_
      intro k hk _
      dsimp only
      rw [child_size]
      apply ih _ (show nextExp r < r by unfold nextExp; omega)
      intro i hi
      rw [← child_size] at hi ⊢
      exact short_child (plan r) D hk x (by rwa [← plan_size]) i hi



/-- Direct column law, independent of the choice of exponent for D.N. -/
theorem column (x y : Rg D) (hx : cnorm x ≤ 16) :
    embed D.N D.N (product D D.e 5 (Schoolbook.coeff x) (Schoolbook.coeff y)) = x*y := by
  have hb (i : ℕ) (hi : i < D.N) : zabs (Schoolbook.coeff x i) < 2^5 := by
    rw [Schoolbook.coeff, dite_eq_left hi]
    exact ((zabs_coeffs_le_cnorm _ _).trans hx).trans_lt (by decide)
  have ex : embed D.N D.N (Schoolbook.coeff x) = x := (Schoolbook.expand x).symm
  have ey : embed D.N D.N (Schoolbook.coeff y) = y := (Schoolbook.expand y).symm
  exact (product_eq D D.e 5 _ (Schoolbook.coeff y) hb).trans (congrArg₂ (· * ·) ex ey)

/-- Adapter for one frequency. Pad the reduced product with a zero high half. -/
def point (r b : ℕ) (x y : Mem D) : Mem D :=
  let z := product D r b (tab p.M 0 (diff p x)) (tab p.M 0 (diff p y))
  fun i => if i < p.M then z i else 0

theorem point_eq {r b : ℕ} (hr : p.M = 2^r) (x y : Mem D)
    (hx : ∀ i < p.M, zabs (diff p x i) < 2^b) :
    view p (point p D r b x y) = view p (cyclic p x y) := by
  have pad (z : Mem D) :
      view p (fun i => if i < p.M then z i else 0) = embed p.M p.M z := by
    rw [← Stripes.folded, embed, embed]
    refine sum_congr rfl fun i hi => ?_
    rw [diff, ite_eq_left (mem_range.mp hi), ite_eq_right (by omega), sub_zero]
  rw [point, pad, altCyclic, ← Stripes.folded, ← Stripes.folded]
  have e := product_eq D r b (tab p.M 0 (diff p x)) (tab p.M 0 (diff p y)) (by
    intro i hi
    rw [← hr] at hi
    rw [tab_at _ _ hi]
    exact hx i hi)
  rw [← hr, tab_embed, tab_embed] at e
  exact e

/-! ## Explicit resource model

A unit is a word access, move or simple word operation. The budgets include
the tables, padding and strided accesses. No cost is assigned to a whole
scalar multiply as a primitive. Index operations are on public addresses.
-/

/-- Eight units per output cell at a merge (two reads, one sum, one
write, and four units for allocation, rotation addressing and routing). -/
def fftCost (width : ℕ) : ℕ → ℕ
  | 0 => 8*width
  | h+1 => 2*fftCost width h + 8*width*2^(h+1)

theorem fftCost_eq (w h : ℕ) : fftCost w h = 8*w*2^h*(h+1) := by
  induction h with
  | zero => simp [fftCost]
  | succ h ih => rw [fftCost, ih, pow_succ]; ring

/-- Three transforms, 16 additional units per grid cell for folding,
packing, padding and copies, then a three-way fold of gathered cells and normalization.
One halving per normalization bit is budgeted, even though the rotations
could be combined. -/
def localCost :=
  3 * fftCost p.P (p.l+1) + 16*p.P*p.T + (64+4*(p.l+1))*(p.B*p.m)

theorem localCost_eq :
    localCost p = (196*p.l+580)*(p.B*p.m) := by
  rw [localCost, fftCost_eq, ← p.T_eq]
  unfold Plan.P Plan.M Plan.T
  ring

/-- The leaf budget includes even unsuccessful tests in the inner sums.
For n ≤ 8 there are 2n³ tests, n² scalar products and n output differences. -/
def leafCost (n b : ℕ) := 8*n^3 + 16*n^2*(b+1) + 16*n

def work (r b : ℕ) : ℕ :=
  if _h : r ≤ 3 then leafCost (2^r) b else
    localCost (plan r) + (plan r).B * work (nextExp r) (b+((plan r).l+2))
termination_by r
decreasing_by unfold nextExp; omega

theorem volume_eq (r : ℕ) : (plan r).B * 2^nextExp r = 2*2^r := by
  rw [← child_size]
  conv_rhs => rw [plan_size r]
  unfold Plan.M
  ring

theorem leaf_le {r : ℕ} (hr : r ≤ 3) (b : ℕ) :
    leafCost (2^r) b ≤ 1024*2^r*(b+1) := by
  interval_cases r <;> simp [leafCost] <;> omega

/-- A recursion depth budget h suffices whenever r-2 ≤ 2^h. The total
child volume doubles per level. A decrease in b+5r pays for local work. -/
theorem work_le (h r b : ℕ) (hr : r ≤ 2^h+2) :
    work r b ≤ 1024 * 2^r * 2^h * (b+5*r+1) := by
  induction r using Nat.strong_induction_on generalizing b h with
  | ind r ih =>
    rw [work]
    split
    · rename_i hs
      apply (leaf_le hs b).trans
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (by omega)
    · rename_i hs
      cases h with
      | zero => simp at hr; omega
      | succ h =>
        rw [pow_succ] at hr ⊢
        have hl : (plan r).l = r/2 := rfl
        have hn : nextExp r < r := by unfold nextExp; omega
        have hd : nextExp r ≤ 2^h+2 := by unfold nextExp; omega
        have hb : b+((plan r).l+2)+5*nextExp r+1 ≤ b+5*r := by unfold nextExp; omega
        have hc : 196*(plan r).l+580 ≤ 1024*(2^h*2) := by
          have := Nat.two_pow_pos h
          omega
        apply Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left (plan r).B
          ((ih _ hn h _ hd).trans (Nat.mul_le_mul_left _ hb))) |>.trans
        rw [localCost_eq, ← plan_size]
        calc
          _ ≤ (1024*(2^h*2))*2^r + (plan r).B *
              (1024*2^nextExp r*2^h*(b+5*r)) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _
          _ = 1024*2^r*(2^h*2)*(b+5*r+1) := by
            have e := volume_eq r
            linear_combination 1024*2^h*(b+5*r)*e

theorem work_bound (r b : ℕ) :
    work r b ≤ 2048 * 2^r * (r+1) * (b+5*r+1) := by
  apply (work_le (Nat.clog 2 (r+1)) r b (by
    have := Nat.le_pow_clog (by decide : 1 < 2) (r+1)
    omega)).trans
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (altPow_clog r))).trans
  exact le_of_eq (by ring)



/-! ## Reuse of the existing tape kernel at the leaves

The counter tape is supplied by the caller and is public. The number of
digits may exceed Nat.size K. Capping at K suffices for canonical words.
-/
namespace Kernel
open Cslib Turing SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog
open SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.ExpLUTArith Short LogHalf

def loaded (K b x y : ℕ) : Short.S := fun i =>
  [[], Component.bitsBE K x, Component.bitsBE K y, [], [], [], [], [],
    List.replicate (min b K) false].getD i.val []

theorem width (K b x y : ℕ) : maxLen (loaded K b x y) ≤ K := by
  apply (maxLen_le_iff _ _).mpr
  intro i
  apply ArithAddTM.length_getD_le
  simp

theorem prep {K x y : ℕ} (b : ℕ) (hk : 0 < K) (hx : x < 2 ^ K) (hy : y < 2 ^ K) :
    Holds K (adjust K x (hd (Component.bitsBE K x))) (adjust K y (hd (Component.bitsBE K x)) % modQ K) 0
      (run pre (loaded K b x y)) ∧ (run pre (loaded K b x y) 8).length = min b K := by
  obtain ⟨h0, h1, h2⟩ := run_orient .times (loaded K b x y) rfl rfl hx hy
  have hp := run_pad _ (h0.trans rfl) h1 h2 (adjust_lt hx _) (adjust_lt hy _)
  simp only [flipX, flipY] at hp
  have hya : adjust K y (hd (Component.bitsBE K x)) < 2 * modQ K := by
    have := adjust_lt hy (hd (Component.bitsBE K x))
    change _ < 2 * (2^K-1)
    have := Nat.one_lt_two_pow (show K ≠ 0 by omega)
    omega
  constructor
  · simp only [LogHalf.pre, run_seqs_cons, run_seqs_nil]
    rw [red (by decide) (by decide) _ hp.modulus hp.rhs hk hya]
    constructor <;> simp [hp.blank, hp.lhs, hp.acc, hp.modulus, hp.zero, hp.one]
  · rw [run_eq_of_preserves _ pre_cf pre_pres8]
    exact List.length_replicate

theorem run_scalar (b : ℕ) (x y : ZMod D.q) (hx : zabs x < 2^b) :
    run mulMain (loaded D.K b x.val y.val) =
      fun i => [[], Component.bitsBE D.K (scalar D b x y).val].getD i.val [] := by
  have ⟨hl, hu⟩ := Short.modulus D.K_pos
  have hxl := (ZMod.val_lt x).trans hu
  have hyl := (ZMod.val_lt y).trans hu
  obtain ⟨hp, h8⟩ := prep b D.K_pos hxl hyl
  let s := hd (Component.bitsBE D.K x.val)
  let a := adjust D.K x.val s
  let v := adjust D.K y.val s
  have ha : a < 2^min b D.K := by
    rcases le_total b D.K with h | h
    · rw [min_eq_left h]
      exact (Short.magnitude D.K_pos x).trans_lt hx
    · rw [min_eq_right h]
      exact adjust_lt hxl _
  have h0 : Holds D.K (a / 2 ^ 0) (2 ^ 0 * (v % D.q) % D.q)
      (a % 2 ^ 0 * (v % D.q) % D.q) (run pre (loaded D.K b x.val y.val)) := by
    simpa [Nat.mod_mod, Nat.mod_one] using hp
  have hr := run_rounds D.K_pos a (v % D.q) (adjust_lt hxl _)
    (Nat.mod_lt _ hl) _ 0 _ h0 h8
  have hv : a * v % modQ D.K = (scalar D b x y).val := by
    rw [scalar_eq D _ _ _ hx, ← ZMod.val_natCast (modQ D.K) _, Nat.cast_mul,
      Short.cast_adjust x, Short.cast_adjust y]
    split <;> simp
  simp only [zero_add, Nat.mod_eq_of_lt ha, Nat.mul_mod_mod, hv] at hr
  rw [mulMain, run_seqs_cons, run_seqs_cons, run_seqs_nil, run_loop_roundStep, h8,
    post, run_seq]
  exact finish_run _ (by simp [run_prim, Prim.apply, hr.1.blank])
    (by simp [run_prim, Prim.apply, hr.1.acc]) ((ZMod.val_lt _).trans hu)

/-- Time on the loaded tapes, including the sign adjustment, modular
reductions, every round, and the final removal of the padding bit. -/
theorem time (K b x y : ℕ) :
    exactTime mulMain (loaded K b x y) ≤ 10000*(K+1)*(b+1) := by
  have h₁ := lf_bound pre pre_cf pre_free (width K b x y)
  have h₂ := loop_le 8 mulStep step_cf step_free h₁.2
  have h₃ := lf_bound post post_cf post_free (loop_len 8 mulStep step_cf step_free h₁.2)
  have hlen : (run pre (loaded K b x y) 8).length = min b K := by
    rw [run_eq_of_preserves _ pre_cf pre_pres8]
    exact List.length_replicate
  rw [hlen, pcount_pre, pcount_step] at h₂
  rw [hlen, pcount_pre, pcount_step, pcount_post] at h₃
  rw [pcount_pre] at h₁
  change exactTime pre (loaded K b x y) +
    (exactTime (.loop 8 mulStep) (run pre (loaded K b x y)) +
     exactTime post (run (.loop 8 mulStep : Short.P) (run pre (loaded K b x y)))) ≤ _
  apply (Nat.add_le_add h₁.1 (Nat.add_le_add h₂ h₃.1)).trans
  have h := Nat.min_le_right b K
  have g := Nat.min_le_left b K
  have hg := Nat.mul_le_mul g h
  have hj := Nat.mul_le_mul_right K g
  nlinarith

end Kernel



/-- Number of actual recursive calls in the padded frequency bank. -/
theorem odd_cost (c : ℕ) :
    (∑ k ∈ range p.T, if k%2 = 0 then 0 else c) = p.B*c := by
  rw [Plan.T, mul_comm, altSumBlocks]
  simp [sum_range_succ, Nat.add_mod]

/-! The next orders are for upper bounds on the algorithmic model only.
They are not reports for a circuit. No additional parameter is installed. -/
namespace Budget
open SigabaNeo.Circuit Stripes.Grid

def bitWork (K r b : ℕ) := 10000*(K+1)*work r b

def logLength (S : ℕ) : Size := .add (.const (addr S + 1)) (.mul 2 ell)

def cap (S : ℕ) (n r : Size) : Size :=
  10000 * (width S + 1) * (2048*n*(r+1)*(5+5*r+1))

def larger (S : ℕ) := cap S (.mul (.pow2 (logLength S)) (.mul 2 (.add ell 1)))
  (logLength S + (ell+1))

theorem larger_le (S κ : ℕ) :
    let l := Nat.clog 2 (κ+1)
    bitWork (dims S κ).K (ringExp S κ) 5 ≤ (larger S).evalK κ := by
  intro l
  let r := addr S + 1 + 2*l
  have hn : 2^(r + Nat.clog 2 (l+1)) ≤ 2^r * (2*(l+1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (altPow_clog l)
  have hl : Nat.clog 2 (l+1) ≤ l+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  change 10000*((dims S κ).K+1) * work (r+Nat.clog 2 (l+1)) 5 ≤
    10000*((dims S κ).K+1) * (2048*(2^r*(2*(l+1)))*(r+(l+1)+1)*(5+5*(r+(l+1))+1))
  apply Nat.mul_le_mul_left
  apply (work_bound _ _).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) (by omega)) (by omega)

theorem larger_order (S : ℕ) : IsTheta (larger S).evalK ⟨3,4⟩ :=
  Size.order_sound (e := larger S) rfl

end Budget



/-! ## Aggregate leaf time and storage

Count the actual time of every invocation of the loaded scalar tape kernel.
The other operations remain in the access model of localCost. -/
namespace Accounting
open SigabaNeo.Tape SigabaNeo.Tape.Prog

def leafTime (n b : ℕ) (x y : Mem D) :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    exactTime LogHalf.mulMain (Kernel.loaded D.K b (x i).val (y j).val)

theorem leafTime_le (n b : ℕ) (x y : Mem D) :
    leafTime D n b x y ≤ 10000*(D.K+1)*leafCost n b := by
  calc
    _ ≤ ∑ _i ∈ range n, ∑ _j ∈ range n, 10000*(D.K+1)*(b+1) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => Kernel.time _ _ _ _
    _ = 10000*(D.K+1)*(n^2*(b+1)) := by simp only [sum_const, card_range, smul_eq_mul]; ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      unfold leafCost
      rw [mul_assoc 16 (n^2)]
      omega

def kernelTime (r b : ℕ) (x y : Mem D) : ℕ :=
  if _h : r ≤ 3 then leafTime D (2^r) b x y else
    let a := plan r
    let u := pass a false (chunk a x)
    let v := pass a false (chunk a y)
    ∑ k ∈ range a.T, if k%2 = 0 then 0 else
      kernelTime (nextExp r) (b+(a.l+2))
        (tab a.M 0 (diff a (u k))) (tab a.M 0 (diff a (v k)))
termination_by r
decreasing_by unfold nextExp; omega

theorem kernelTime_le (r b : ℕ) (x y : Mem D) :
    kernelTime D r b x y ≤ Budget.bitWork D.K r b := by
  unfold Budget.bitWork
  induction r using Nat.strong_induction_on generalizing b x y with
  | ind r ih =>
    rw [kernelTime, work]
    split
    · exact leafTime_le _ _ _ _ _
    · have hn : nextExp r < r := by unfold nextExp; omega
      refine le_trans (b := ∑ k ∈ range (plan r).T, if k%2 = 0 then 0 else
        10000*(D.K+1)*work (nextExp r) (b+((plan r).l+2))) ?_ ?_
      · apply sum_le_sum
        intro k _
        split
        · exact le_rfl
        · exact ih _ hn _ _ _
      · rw [odd_cost, mul_left_comm (plan r).B]
        exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- Two full grids suffice for recursive FFT storage in a depth-first
schedule. Retain the first half while computing the second, then merge
both halves into the output. -/
def fftSpace (w : ℕ) : ℕ → ℕ
  | 0 => w
  | h+1 => max (w*2^h + fftSpace w h) (2*w*2^(h+1))

theorem fftSpace_le (w h : ℕ) : fftSpace w h ≤ 2*w*2^h := by
  induction h with
  | zero => simp [fftSpace]; omega
  | succ h ih =>
    rw [fftSpace, pow_succ]
    apply max_le _ le_rfl
    rw [mul_assoc] at ih ⊢
    nlinarith

/-- Three resident tables plus FFT workspace, two folded arguments and
one result, each charged a whole grid. Eight grid equivalents = 64n words.
Reuse the child arena across odd frequencies. -/
def space (r : ℕ) : ℕ :=
  if _h : r ≤ 3 then 64*2^r else
    6*(plan r).T*(plan r).P + fftSpace (plan r).P ((plan r).l+1) + space (nextExp r)
termination_by r
decreasing_by unfold nextExp; omega

theorem space_le (r : ℕ) : space r ≤ 128*2^r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rw [space]
    split
    · omega
    · have hn : nextExp r < r := by unfold nextExp; omega
      have hp : 2*2^nextExp r ≤ 2^r := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) hn
      have ht := Stripes.area (plan r)
      rw [← plan_size] at ht
      have hf := fftSpace_le (plan r).P ((plan r).l+1)
      rw [← Plan.T_eq, mul_assoc, mul_comm (plan r).P, ht] at hf
      rw [mul_assoc, ht]
      have := ih _ hn
      omega

end Accounting


end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.CoeffFFT
