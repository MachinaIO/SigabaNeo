import PE.ExpLUT.Practical.Scalar.Mass
import PE.ExpLUT.Practical.Smoothing
import SigabaNeoStd.Lattices.Gaussian.Facts

/-! Shifted integer Gaussian sums, both tails and the alternating bin layout. -/
namespace AdvancedEncryption.ExpLUT.ScalarCertificate
noncomputable section

section
namespace ScalarSmoothing
open DensityBounds

def Shifted : Prop :=
  ∀ s : ℝ, 8 ≤ s → ∀ a : ℤ,
    Summable (weight s a) ∧
    (∑' z, weight s a z) ∈ Set.Icc (s * (1-1/2^160)) (s * (1+1/2^160))

open SigabaNeo.Lattices ProbabilityTheory ZLattice MeasureTheory

theorem shiftedMass : Shifted := by
  intro s hs a
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (a:ℝ) / 2^64
  let e : ℤ ≃ perp B0 := ⟨ptZ, fun z => toInt z.val 0, toInt_ptZ, fun z => (eq_ptZ z).symm⟩
  let f := fun z : perp B0 => gaussianWeight s (z.val - c)
  have hf : weight s a = f ∘ e := by
    funext z
    change Real.exp _ = gaussianWeight s ((ptZ z).val - c)
    simp only [gaussianWeight, EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply,
      Real.norm_eq_abs, Real.sqrt_sq_eq_abs, sq_abs]
    rfl
  rw [hf]
  refine ⟨(summable_gaussianWeight (perp B0) s (by linarith) c).comp_injective e.injective, ?_⟩
  have h := Practical.Smoothing.shifted hs c
  rw [Practical.Smoothing.unit_covolume, div_one] at h
  exact (e.tsum_eq f).symm ▸ h

end ScalarSmoothing
end

section
open DyadicRows PointBounds ScaleBounds DensityBounds
namespace IdealWindow

def base (a : ℤ) := a / U
def left (a : ℤ) (k : ℕ) := base a - k
def right (a : ℤ) (k : ℕ) := base a + 1 + k

def active (a : ℤ) (L : ℕ) :=
  (Finset.range L).image (left a) ∪ (Finset.range L).image (right a)

def Window : Prop :=
  ∀ r ∈ rows, ∀ a : ℤ,
    let S := active a (length r)
    S.card = 2 * length r ∧
    (∑ z ∈ S, rawDistance a z) = (length r:ℝ)^2 ∧
    ∃ tail : ℝ, 0 ≤ tail ∧
      width r * (1 - 1/2^160) ≤ (∑ z ∈ S, weight (width r) a z) + tail ∧
      tail ≤ ((r.d:ℝ) * length r + r.n) / (2^99 * (r.d:ℝ) * length r)

open WordMass
set_option maxHeartbeats 2000000

private theorem side {L b σ : ℝ} (ps : 0 < σ) (pl : 0 < L) (hl : 12*σ ≤ L)
    (hb : L ≤ b) (decay : Real.exp (-72) ≤ 1/2^100)
    (f : ℕ → ℝ) (sum : Summable f) (he : ∀ i : ℕ, f i = bell ((b+i)/σ)) :
    (∑' i, f i) ≤ (1 + σ^2/L) / 2^100 := by
  have hfirst : f 0 ≤ 1/2^100 := by
    rw [he, Nat.cast_zero, add_zero, bell]
    apply le_trans _ decay
    rw [Real.exp_le_exp]
    have h : 12 ≤ b/σ := (le_div_iff₀ ps).mpr (hl.trans hb)
    nlinarith
  have step (n : ℕ) : (1+L/σ^2) * f (n+1) ≤ f n := by
    rw [he, he, bell, bell, Nat.cast_add, Nat.cast_one]
    refine (mul_le_mul_of_nonneg_right (show 1+L/σ^2 ≤ Real.exp (L/σ^2) by
      linarith [Real.add_one_le_exp (L/σ^2)]) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h := (((summable_nat_add_iff 1).mpr sum).mul_left (1+L/σ^2)).tsum_le_tsum step sum
  rw [tsum_mul_left] at h
  apply le_of_mul_le_mul_left _ pl
  field_simp at h ⊢
  linarith only [h, congrArg (fun x => x * σ^2) sum.tsum_eq_zero_add,
    congrArg (fun x => x * L) sum.tsum_eq_zero_add,
    mul_le_mul_of_nonneg_right hfirst (show 0 ≤ L+σ^2 by positivity)]

private theorem pair (a : ℤ) (i : ℕ) :
    rawDistance a (left a i) = a/u - base a + i ∧
    rawDistance a (right a i) = (base a:ℝ) + 1 - a/u + i := by
  have hb : ⌊(a:ℝ)/u⌋ = base a := by
    rw [show u = (U:ℝ) by norm_num [u,U], Int.floor_div_natCast, Int.floor_intCast]
    rfl
  have hl := Int.floor_le ((a:ℝ)/u)
  have hu := Int.lt_floor_add_one ((a:ℝ)/u)
  rw [hb] at hl hu
  unfold rawDistance left right
  push_cast
  rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) i]),
      abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) i])]
  constructor <;> ring

theorem window : Window := by
  have acc := ScaleBounds.accurate
  have est := WordMass.estimate
  have smooth := ScalarSmoothing.shiftedMass
  intro r hr a
  obtain ⟨pd,ps,hvar,hw,_,hl,ha⟩ := acc r hr
  obtain ⟨sum,hm,_⟩ := smooth _ hw a
  let L := length r
  let F := weight (width r) a
  have pl : (0:ℝ) < L := lt_of_lt_of_le (by positivity : 0 < 12*sigma r) hl
  have li : Function.Injective (left a) := by intro x y; unfold left; omega
  have ri : Function.Injective (right a) := by intro x y; unfold right; omega
  have dis : Disjoint ((Finset.range L).image (left a)) ((Finset.range L).image (right a)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h2
    unfold left right at he
    omega
  dsimp only [active]
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ li,
      Finset.card_image_of_injective _ ri, Finset.card_range, Finset.sum_union dis,
      Finset.sum_image li.injOn, Finset.sum_image ri.injOn]
  refine ⟨by omega,?_,?_⟩
  · rw [← Finset.sum_add_distrib]
    unfold L
    generalize length r = n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, (pair a n).1, (pair a n).2, Nat.cast_succ]
      ring
  let e := Equiv.intEquivNatSumNat.symm.trans (Equiv.subLeft (base a))
  have sl : Summable (F ∘ left a) := sum.comp_injective li
  have sr : Summable (F ∘ right a) := sum.comp_injective ri
  have he : F ∘ e ∘ Sum.inr = F ∘ right a := by
    funext n
    change F (base a - Int.negSucc n) = F (base a + 1 + n)
    rw [Int.negSucc_eq]
    congr 1
    omega
  have total : (∑' z, F z) = (∑' n, F (left a n)) + ∑' n, F (right a n) := by
    rw [← e.tsum_eq F]
    change (∑' z, (F ∘ e) z) = _
    have hr' : Summable ((F ∘ e) ∘ Sum.inr) := by rw [Function.comp_assoc, he]; exact sr
    rw [Summable.tsum_sum (f:= F ∘ e) sl hr']
    exact congrArg ((∑' n, F (left a n)) + ·) (congrArg (fun g : ℕ → ℝ => ∑' i, g i) he)
  let f := fun n : ℕ => F (left a (n+L))
  let g := fun n : ℕ => F (right a (n+L))
  refine ⟨(∑' n, f n) + (∑' n, g n), add_nonneg
    (tsum_nonneg (fun _ => (Real.exp_pos _).le)) (tsum_nonneg (fun _ => (Real.exp_pos _).le)), ?_, ?_⟩
  · refine hm.trans (le_of_eq ?_)
    rw [Finset.sum_union dis, Finset.sum_image li.injOn, Finset.sum_image ri.injOn]
    change (∑' z, F z) = _
    rw [total]
    change (∑' n, (F ∘ left a) n) + (∑' n, (F ∘ right a) n) = _
    rw [← sl.sum_add_tsum_nat_add L, ← sr.sum_add_tsum_nat_add L]
    simp only [Function.comp_apply, F, f, g, L]
    ring
  · have aux (m : ℕ → ℤ) (b : ℝ) (sm : Summable (F ∘ m))
        (hb : ∀ n : ℕ, rawDistance a (m n) = b+n) :
        (∑' n : ℕ, F (m (n+L))) ≤ (1 + sigma r ^ 2/L) / 2^100 := by
      have pb : 0 ≤ b := by
        have h := hb 0
        rw [Nat.cast_zero, add_zero] at h
        exact h ▸ (abs_nonneg _ : 0 ≤ rawDistance a (m 0))
      apply side ps pl hl (b:=b+L) (by linarith) est.2.2 _ ((summable_nat_add_iff L).mpr sm)
      intro i
      rw [Function.comp_apply, show F (m (i+L)) = _ from (ha a _).2.1, hb, Nat.cast_add]
      ring_nf
    have h := add_le_add (aux _ _ sl (fun i => (pair a i).1)) (aux _ _ sr (fun i => (pair a i).2))
    apply h.trans
    have hd : (0:ℝ) < r.d := by exact_mod_cast pd
    change _ ≤ ((r.d:ℝ)*L+r.n)/(2^99*(r.d:ℝ)*L)
    field_simp
    linarith only [hvar]

end IdealWindow
end

section
open DyadicRows ScaleBounds IdealWindow PointBounds DensityBounds
namespace FiniteBins

def count (r : Row) := 2 * r.half
def pairs (r : Row) := (Finset.range (count r)) ×ˢ (Finset.range r.step)
def allPairs (r : Row) := (Finset.range (count r + 1)) ×ˢ (Finset.range r.step)

def pointAt (a : ℤ) (m : ℕ) (p : ℕ × ℕ) :=
  let k := p.1/2 * m + p.2
  if p.1 % 2 = 0 then left a k else right a k

def point (r : Row) (a : ℤ) := pointAt a r.step

def bin (r : Row) (a : ℤ) (i : ℕ) :=
  if i = count r then 0 else word r a (point r a (i,0))

def cumul (r : Row) (a : ℤ) (i : ℕ) :=
  ((List.range i).map (bin r a)).sum

def total (r : Row) (a : ℤ) := cumul r a (count r + 1)
def positions (r : Row) (a : ℤ) := (allPairs r).image (point r a)

def Layout : Prop :=
  ∀ r ∈ rows, ∀ a : ℤ, (r.kind = 0 → a = 0) →
    0 < r.step ∧ r.step ∣ U ∧ 0 < total r a ∧ total r a ≤ r.total ∧
    (pairs r).image (point r a) = active a (length r) ∧
    Set.InjOn (point r a) (allPairs r) ∧
    ∀ p ∈ pairs r, bin r a p.1 = word r a (point r a (p.1,0)) ∧
      rawDistance a (point r a (p.1,0)) ≤ rawDistance a (point r a p) ∧
      (r.step = 1 → point r a (p.1,0) = point r a p)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem inside (r : Row) (a : ℤ) (hm : 0 < r.step) :
    (pairs r).image (point r a) = active a (length r) := by
  ext z
  simp only [pairs, active, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, length, count]
  constructor
  · rintro ⟨⟨i,d⟩,⟨hi,hd⟩,rfl⟩
    have h : i/2 * r.step + d < r.half * r.step := by
      have hh := Nat.mul_le_mul_right r.step (show i/2+1 ≤ r.half by dsimp at hi; omega)
      rw [Nat.add_mul, one_mul] at hh
      dsimp at hd
      omega
    unfold point pointAt
    dsimp only
    split
    · exact .inl ⟨_,h,rfl⟩
    · exact .inr ⟨_,h,rfl⟩
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · have h := (Nat.div_lt_iff_lt_mul hm).mpr hi
      refine ⟨(2*(i/r.step), i%r.step), ⟨by dsimp; omega, Nat.mod_lt _ hm⟩, ?_⟩
      simp [point, pointAt, Nat.div_add_mod, Nat.mul_comm (i/r.step) r.step]
    · have h := (Nat.div_lt_iff_lt_mul hm).mpr hi
      refine ⟨(2*(i/r.step)+1, i%r.step), ⟨by dsimp; omega, Nat.mod_lt _ hm⟩, ?_⟩
      have hh : (2*(i/r.step)+1)/2 = i/r.step := by omega
      simp [point, pointAt, hh, Nat.div_add_mod, Nat.mul_comm (i/r.step) r.step]

private theorem inject (r : Row) (a : ℤ) (hm : 0 < r.step) :
    Set.InjOn (point r a) (allPairs r) := by
  rintro ⟨i,d⟩ h ⟨j,e⟩ k eq
  have hd : d < r.step := Finset.mem_range.mp (Finset.mem_product.mp h).2
  have he : e < r.step := Finset.mem_range.mp (Finset.mem_product.mp k).2
  have unique (h : i/2 * r.step + d = j/2 * r.step + e) : i/2 = j/2 ∧ d=e := by
    rw [mul_comm (i/2),mul_comm (j/2)] at h
    have q := congrArg (· / r.step) h
    simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt hd, Nat.div_eq_of_lt he, add_zero] at q
    exact ⟨q, by rw [q] at h; omega⟩
  simp only [point, pointAt, left, right] at eq
  split_ifs at eq <;> try omega
  all_goals
    have h := unique (by omega)
    congr 1 <;> omega

private theorem center (a : ℤ) : (base a:ℝ) ≤ a/u ∧ (a:ℝ)/u < base a + 1 := by
  have h : ⌊(a:ℝ)/u⌋ = base a := by
    rw [show u = (U:ℝ) by norm_num [u,U], Int.floor_div_natCast, Int.floor_intCast]
    rfl
  rw [← h]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

private theorem succ (r : Row) (a : ℤ) (i : ℕ) :
    cumul r a (i+1) = cumul r a i + bin r a i := by simp [cumul,List.range_succ]

private theorem grid :
    ((List.range 48).map (fun i =>
      WordMass.mass (raw 0 (pointAt 0 (2^48) (i,0)) * (U^2 / 2^112) / U))).sum =
      64685874591157678614 := by decide +kernel

theorem layout : Layout := by
  have cert := DyadicRows.certified
  have acc := ScaleBounds.accurate
  intro r hr a ha
  obtain ⟨_,ps,_,hw,hvar,hL,hword⟩ := acc r hr
  have hc := cert.2.2.2.2.2.2 r hr
  simp only [check, Bool.and_eq_true] at hc
  have hs := hc.1.1.1.1.2
  have hm : 0 < r.step ∧ r.step ∣ U ∧ 0 < count r := by
    unfold shape at hs
    split at hs
    · obtain ⟨hh,he,_⟩ := of_decide_eq_true hs
      rw [he,count,hh]
      decide +kernel
    · obtain ⟨_,_,hh,he,_⟩ := of_decide_eq_true hs
      rw [he,count,hh]
      exact ⟨by decide,one_dvd _,by positivity⟩
  refine ⟨hm.1,hm.2.1,?_,?_,inside r a hm.1,inject r a hm.1,?_⟩
  · have σ : 1 ≤ sigma r := by
      have he : width r ≤ 3*sigma r := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩) ps.le
      linarith
    have hd : rawDistance a (base a) / sigma r ≤ 1 := by
      rw [div_le_iff₀ ps, one_mul, rawDistance, abs_le]
      constructor <;> linarith [center a]
    have hn : 0 ≤ rawDistance a (base a) / sigma r := div_nonneg (abs_nonneg _) ps.le
    have he : 1/2 ≤ weight (width r) a (base a) := by
      rw [(hword a (base a)).2.1, WordMass.bell]
      exact le_trans (by nlinarith) (Real.add_one_le_exp _)
    have hdelt : r.delta < 2*U := by
      have ht : rows.all (fun z => decide (z.delta < 2*U)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp ht r hr)
    have hd' : (r.delta:ℝ) < 2*u := by unfold u; unfold U at hdelt; exact_mod_cast hdelt
    have h0 : 0 < word r a (base a) := by
      by_contra! h
      have hb := (abs_le.mp (hword a (base a)).2.2).1
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at hb
      have hh : rawDistance a (base a) ≤ 1 := by
        rw [rawDistance,abs_le]; constructor <;> linarith [center a]
      have hd0 := mul_le_of_le_one_right (Nat.cast_nonneg r.delta) hh
      unfold u at hb hd' he
      linarith only [hb,hd',he,hd0]
    have bey : 0 < bin r a 0 := by
      rw [bin, ite_eq_right (Ne.symm hm.2.2.ne')]
      simpa [point,pointAt,left] using h0
    have aux (n : ℕ) : 0 < cumul r a (n+1) := by
      induction n with
      | zero => rw [succ]; omega
      | succ i ih => rw [succ]; omega
    exact aux _
  · rw [total, succ, bin, ite_eq_left rfl, add_zero]
    by_cases h : r.kind = 0
    · simp only [shape,h,↓reduceIte,decide_eq_true_eq] at hs
      have map := hc.1.1.1.1.1
      simp only [mapping,h,↓reduceIte,decide_eq_true_eq] at map
      have he : cumul r a (count r) =
          ((List.range 48).map (fun i =>
          WordMass.mass (raw 0 (pointAt 0 (2^48) (i,0)) * (U^2 / 2^112) / U))).sum := by
        unfold cumul
        rw [count,hs.1,ha h]
        congr 1
        apply List.map_congr_left
        intro i hi
        have hn : i ≠ count r := by
          rw [count,hs.1]
          exact (List.mem_range.mp hi).ne
        simp only [bin,ite_eq_right hn,word,point,hs.2.1,map.1]
      rw [he,grid,hs.2.2.1]
    · simp only [shape,h,↓reduceIte,decide_eq_true_eq] at hs
      have aux (n : ℕ) : cumul r a n ≤ n*U := by
        induction n with
        | zero => simp [cumul]
        | succ i ih =>
          rw [succ,Nat.succ_mul]
          apply Nat.add_le_add ih
          unfold bin
          split
          · omega
          · have hu := (hword a (point r a (i,0))).1
            rw [show u = (U:ℝ) by norm_num [u,U]] at hu
            exact_mod_cast hu
      exact (aux _).trans (by rw [hs.2.2.2.2.1,count])
  · rintro ⟨i,d⟩ hp
    obtain ⟨hi,hd⟩ := Finset.mem_product.mp hp
    have hi' := Finset.mem_range.mp hi
    have hd' := Finset.mem_range.mp hd
    refine ⟨ite_eq_right hi'.ne,?_,fun h => by dsimp at hd'; rw [h] at hd'; simp [show d=0 by omega]⟩
    simp only [point,pointAt,rawDistance,add_zero]
    generalize i/2 * r.step = k
    split <;> simp only [left,right] <;> push_cast
    all_goals
      have hh := center a
      have nn : (0:ℝ) ≤ (k:ℝ) := by positivity
      have nd : (0:ℝ) ≤ d := by positivity
      rw [abs_le]
      constructor <;> linarith [le_abs_self ((base a:ℝ) + 1 + ((k:ℝ) + d) - a/u),
        neg_le_abs ((base a:ℝ) - ((k:ℝ) + d) - a/u)]

end FiniteBins
end

end
end AdvancedEncryption.ExpLUT.ScalarCertificate
