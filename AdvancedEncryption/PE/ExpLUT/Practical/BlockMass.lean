import PE.ExpLUT.Practical.ConcreteTV

/-! Exact block CDT masses from integer ranks. There is no enumeration of
triples of words, even for the white grid. A unit-step bin needs one term,
and a wide bin needs one term per distinct offset. -/
namespace AdvancedEncryption.ExpLUT.Practical.CDT.Block
open Cslib.Probability
open scoped ENNReal
noncomputable section
variable {c : ℕ} (C : Config c) (k : ℕ)

def bins (c : ℕ) := Finset.Icc ((c:ℤ) - c) ((c:ℤ) + c)

def cut (i : ℤ) :=
  (C.weights.cumulative i * 2^k + (C.weights.total - 1)) / C.weights.total

private theorem cut_eq (i : ℤ) : cut C k i = (C.weights.ranked k).cut i := by
  have hp : 0 < C.weights.total := C.weights.pos
  have hr : 0 < (C.weights.total : ℝ) := by exact_mod_cast hp
  have he (a : ℕ) : a < cut C k i ↔ a < (C.weights.ranked k).cut i := by
    rw [cut, Nat.lt_div_iff_mul_lt hp, Nat.add_sub_cancel]
    simp only [Weights.ranked, Nat.lt_ceil, lt_div_iff₀ hr]
    norm_cast
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _ ((he _).mp h)))
    (le_of_not_gt fun h => (lt_irrefl _ ((he _).mpr h)))

private theorem rank_mem (u : Fin (2^k)) : C.weights.findBin k u ∈ bins c := by
  rw [C.weights.findBin_eq]
  let t := C.weights.ranked k
  exact (Finset.mem_filter.mp (show t.lookup u ∈ t.hits u from Finset.min'_mem _ _)).1

private theorem ranks (i : ℤ) (hi : i ∈ bins c) :
    (Finset.univ.filter fun u => C.weights.findBin k u = i).card = cut C k (i+1) - cut C k i := by
  let t := C.weights.ranked k
  rw [cut_eq, cut_eq, ← Nat.card_Ico]
  simp_rw [Weights.findBin_eq]
  refine Finset.card_bij (fun u _ => u.val) (fun u hu => ?_)
    (fun _ _ _ _ he => Fin.ext he) (fun a ha => ?_)
  · exact Finset.mem_Ico.mpr ((t.lookup_iff u i hi).mp (Finset.mem_filter.mp hu).2)
  · have hmax := t.mono (show i + 1 ≤ (c:ℤ) + c + 1 by
      have := (Finset.mem_Icc.mp hi).2
      omega)
    rw [t.hi] at hmax
    let u : Fin (2^k) := ⟨a, (Finset.mem_Ico.mp ha).2.trans_le hmax⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (t.lookup_iff u i hi).mpr (Finset.mem_Ico.mp ha)⟩, rfl⟩

private theorem rank_sum (f : ℤ → ℕ) :
    ∑ u, f (C.weights.findBin k u) =
      ∑ i ∈ bins c, (cut C k (i+1) - cut C k i) * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun u _ => rank_mem C k u)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← ranks C k i hi]
  exact Finset.sum_const_nat fun u hu => congrArg f (Finset.mem_filter.mp hu).2

private theorem offset_sum {m n : ℕ} (f : ℕ → ℕ) :
    ∑ u : Fin (m*n), f (u.val % n) = m * ∑ d : Fin n, f d.val := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Fin.isLt _), Finset.sum_const, Finset.card_fin, smul_eq_mul]

private theorem offsets {s : ℕ} (hs : s ≤ k) (f : ℕ → ℕ) :
    ∑ u : Fin (2^k), f (u.val % 2^s) = 2^(k-s) * ∑ d : Fin (2^s), f d.val := by
  have he : 2^k = 2^(k-s)*2^s := by rw [← pow_add, Nat.sub_add_cancel hs]
  conv_lhs => rw [he]
  exact offset_sum f

def point (i : ℤ) (d : ℕ) :=
  let t := i / 2 * (↑(2^C.shift : ℕ) : ℤ) + d
  if i % 2 = 0 then C.base - t else C.base + 1 + t

def threshold (i : ℤ) (d : ℕ) :=
  let w := C.weights.w i
  let m := C.mass (point C i d)
  if C.shift = 0 then 2^k else
  if w = 0 then (if m = 0 then 0 else 2^k) else min (2^k) ((m * 2^k + (w-1)) / w)

private theorem threshold_le (i : ℤ) (d : ℕ) : threshold C k i d ≤ 2^k := by
  unfold threshold
  dsimp only
  split_ifs <;> simp

private theorem coin_lt (i : ℤ) (d : ℕ) (u : Fin (2^k)) :
    u.val < threshold C k i d ↔
      C.shift = 0 ∨ C.weights.w i * u.val / 2^k < C.mass (point C i d) := by
  unfold threshold
  dsimp only
  by_cases hs : C.shift = 0
  · simp [hs, u.isLt]
  by_cases hw : C.weights.w i = 0
  · simp only [hs, hw, ↓reduceIte, zero_mul, Nat.zero_div, false_or]
    split <;> omega
  simp only [hs, hw, ↓reduceIte, false_or, lt_min_iff, u.isLt, true_and,
    Nat.lt_div_iff_mul_lt (Nat.pos_of_ne_zero hw), Nat.add_sub_cancel,
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
  rw [Nat.mul_comm u.val]

def multiplicity (z : Option ℤ) (i : ℤ) (d : ℕ) :=
  match z with
  | none => 2^k - threshold C k i d
  | some x => if x = point C i d then threshold C k i d else 0

private theorem coin_sum (z : Option ℤ) (i : ℤ) (d : ℕ) :
    (∑ u : Fin (2^k), if z = (if C.shift = 0 ∨ C.weights.w i * u.val / 2^k <
        C.mass (point C i d) then some (point C i d) else none) then 1 else 0) =
      multiplicity C k z i d := by
  let p (u : Fin (2^k)) := u.val < threshold C k i d
  have he : (Finset.univ.filter p).card = threshold C k i d := by
    refine Eq.trans ?_ (Finset.card_range (threshold C k i d))
    refine Finset.card_bij (fun u _ => u.val) (fun u hu =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ he => Fin.ext he) (fun a ha => ?_)
    have ha' := Finset.mem_range.mp ha
    exact ⟨⟨a, ha'.trans_le (threshold_le C k i d)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩
  have hn := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  rw [he, Finset.card_fin] at hn
  cases z with
  | none =>
    refine Eq.trans ?_ (show (Finset.univ.filter fun u => ¬ p u).card =
      2^k - threshold C k i d by omega)
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [p, coin_lt]
    split <;> simp_all
  | some x =>
    by_cases hx : x = point C i d
    · rw [multiplicity, ite_eq_left hx, ← he, Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [coin_lt, hx]
      split <;> simp
    · rw [multiplicity, ite_eq_right hx]
      refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs <;> simp_all

def triples (z : Option ℤ) :=
  ∑ i ∈ bins c, (cut C k (i+1) - cut C k i) *
    (2^(k-C.shift) * ∑ d : Fin (2^C.shift), multiplicity C k z i d.val)

theorem count_eq (hs : C.shift ≤ k) (z : Option ℤ) :
    count C k z = (triples C k z : ℝ≥0∞) / ((2^k : ℕ)^3 : ℕ) := by
  have hcard : Fintype.card (Coins k) = (2^k)^3 := by
    simp only [Coins, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [count, hcard, Finset.card_filter, Fintype.sum_prod_type]
  congr 2
  simp only [Fintype.sum_prod_type, attempt]
  change (∑ u, ∑ v : Fin (2^k), ∑ w : Fin (2^k),
    if z = (if C.shift = 0 ∨ C.weights.w (C.weights.findBin k u) * w.val / 2^k <
        C.mass (point C (C.weights.findBin k u) (v.val % 2^C.shift))
      then some (point C (C.weights.findBin k u) (v.val % 2^C.shift)) else none)
    then 1 else 0) = _
  simp_rw [coin_sum]
  rw [rank_sum C k (fun i => ∑ v : Fin (2^k), multiplicity C k z i (v.val % 2^C.shift))]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (offsets k hs (multiplicity C k z i))

def atom (z : Option ℤ) : ℝ≥0∞ := (triples C k z : ℝ≥0∞) / ((2^k : ℕ)^3 : ℕ)

def positions :=
  ((bins c) ×ˢ (Finset.range (2^C.shift))).image (fun p => point C p.1 p.2)

private theorem outside (x : ℤ) (hx : x ∉ positions C) : atom C k (some x) = 0 := by
  have hz : triples C k (some x) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have ht : ∀ d : Fin (2^C.shift), multiplicity C k (some x) i d.val = 0 := by
      intro d
      exact ite_eq_right (fun he => hx (Finset.mem_image.mpr
        ⟨(i,d.val), Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr d.isLt⟩, he.symm⟩))
    simp [ht]
  simp [atom, hz]

def capped (r : ℕ) : Option ℤ → ℝ≥0∞
  | none => atom C k none ^ r
  | some x => atom C k (some x) * ∑ i ∈ Finset.range r, atom C k none ^ i

theorem retry_eq (hs : C.shift ≤ k) (r : ℕ) (x : Option ℤ) :
    retry C k r x = capped C k r x := by
  cases x with
  | none => rw [abort, count_eq C k hs]; rfl
  | some x =>
    rw [accepted, multiplier, count_eq C k hs]
    simp_rw [count_eq C k hs]
    rfl

/-- Exact finite TV, with the retry cap and abort term included. -/
def finiteTV (r : ℕ) (μ : PMF ℤ) :=
  ∑ z ∈ insert none ((positions C).image some), (capped C k r z - μ.map some z)

theorem finiteTV_iff (hs : C.shift ≤ k) (r : ℕ) (μ : PMF ℤ) (δ : ℝ≥0∞) :
    CloseTo (retry C k r) (μ.map some) δ ↔ finiteTV C k r μ ≤ δ := by
  rw [closeTo_iff_tsum_tsub_le]
  simp_rw [retry_eq C k hs]
  rw [tsum_eq_sum (s := insert none ((positions C).image some)) ?_]
  · rfl
  rintro (_ | x) hx
  · simp at hx
  · have hn : x ∉ positions C := fun h => hx
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some h))
    simp [capped, outside C k x hn]

theorem gaussian_iff (hs : C.shift ≤ k) {s : ℝ} (h : 0 < s) (a : ℤ) (f r : ℕ)
    (δ : ℝ≥0∞) :
    CloseTo (retry C k r) ((roundIdeal h a f).map some) δ ↔
      finiteTV C k r (roundIdeal h a f) ≤ δ :=
  finiteTV_iff C k hs r _ δ

/-- The only real-valued input to the single-trial comparison is the
reference law on the finite output set. -/
def finiteExcess (μ : PMF ℤ) :=
  let total := ∑ x ∈ positions C, atom C k (some x)
  ∑ x ∈ positions C, (atom C k (some x) - μ x * total)

theorem excess_eq (t : BlockSampler.Table) (hs : t.bins.shift ≤ 64) (μ : PMF ℤ) :
    ConcreteTV.excess t μ = finiteExcess t.bins 64 μ := by
  have he (x : ℤ) : ConcreteTV.success t x = atom t.bins 64 (some x) := count_eq _ _ hs _
  have ht : ∑' x, atom t.bins 64 (some x) =
      ∑ x ∈ positions t.bins, atom t.bins 64 (some x) := tsum_eq_sum (outside _ _)
  unfold ConcreteTV.excess finiteExcess
  simp_rw [he, ht]
  exact tsum_eq_sum (fun x hx => by rw [outside _ _ x hx, zero_tsub])

end
end AdvancedEncryption.ExpLUT.Practical.CDT.Block
