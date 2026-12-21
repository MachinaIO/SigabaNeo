import PE.ExpLUT.Practical.Scalar.Window
import Mathlib.Data.Nat.Sqrt

/-! Exact counts, dyadic inequalities and the physical width of each table. -/
namespace AdvancedEncryption.ExpLUT.ScalarCertificate
noncomputable section

section
open DyadicRows PointBounds ScaleBounds FiniteBins IdealWindow
namespace BlockCounts

variable (r : Row) (a : ℤ)

def cut (i : Nat) :=
  (cumul r a i * U + (total r a - 1)) / total r a

def rank (i : Nat) := cut r a (i+1) - cut r a i

def threshold (p : ℕ × ℕ) :=
  let w := bin r a p.1
  let m := word r a (point r a p)
  if r.step = 1 then U else
    if w = 0 then (if m = 0 then 0 else U) else min U ((m*U + (w-1))/w)

def triples (z : Option ℤ) :=
  ∑ p ∈ allPairs r, rank r a p.1 * (U / r.step *
    match z with
    | none => U - threshold r a p
    | some x => if x = point r a p then threshold r a p else 0)

noncomputable def atom (z : Option ℤ) := (triples r a z:ℝ) / u^3
noncomputable def X (z : ℤ) := atom r a (some z)

def Atoms : Prop :=
  ∀ b ∈ rows, ∀ c : ℤ, (b.kind = 0 → c = 0) →
    let S := active c (length b)
    let D := (b.step:ℝ) * total b c / u
    (∑ z ∈ S, X b c z) = 1 - atom b c none ∧
    (b.step = 1 → atom b c none = 0) ∧
    S ⊆ positions b c ∧ (∀ z ∈ positions b c, z ∉ S → X b c z = 0) ∧
    ∀ p ∈ pairs b, D * X b c (point b c p) * u^2 =
      (total b c:ℝ) * ranks (total b c) (cumul b c p.1) (bin b c p.1) *
        (coins b.step (bin b c p.1) (word b c (point b c p)) / u)

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private theorem uc : (U:ℝ) = u := by norm_num [U,u]
private theorem ceiling (x y : ℕ) (hy : 0 < y) :
    (x * U + (y-1)) / y = ⌈(x:ℝ)*u/y⌉₊ := by
  have h (n : ℕ) : n < (x*U+(y-1))/y ↔ n < ⌈(x:ℝ)*u/y⌉₊ := by
    rw [Nat.lt_div_iff_mul_lt hy, Nat.add_sub_cancel, Nat.lt_ceil, lt_div_iff₀
      (show (0:ℝ) < y by exact_mod_cast hy), ← uc]
    norm_cast
  exact le_antisymm (le_of_not_gt fun hh => lt_irrefl _ ((h _).mp hh))
    (le_of_not_gt fun hh => lt_irrefl _ ((h _).mpr hh))

variable (r : Row) (a : ℤ)
private theorem cstep (i : ℕ) :
    cumul r a (i+1) = cumul r a i + bin r a i := by simp [cumul,List.range_succ]

private theorem mono (i : ℕ) : cut r a i ≤ cut r a (i+1) := by
  unfold cut
  rw [cstep]
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)

private theorem empty (i : ℕ) (h : bin r a i = 0) : rank r a i = 0 := by
  simp only [rank,cut,cstep,h,add_zero,Nat.sub_self]

private theorem totalRanks (ht : 0 < total r a) :
    ∑ i ∈ Finset.range (count r + 1), rank r a i = U := by
  have h (n : ℕ) : ∑ i ∈ Finset.range n, rank r a i = cut r a n := by
    induction n with
    | zero =>
      rw [Finset.sum_range_zero,cut,ceiling _ _ ht]
      simp [cumul]
    | succ i ih =>
      rw [Finset.sum_range_succ,ih,rank,Nat.add_sub_of_le (mono r a i)]
  rw [h,cut,ceiling _ _ ht]
  change ⌈(total r a:ℝ)*u/total r a⌉₊ = _
  have hp : (0:ℝ) < total r a := by exact_mod_cast ht
  rw [mul_comm, mul_div_cancel_right₀ _ hp.ne',← uc,Nat.ceil_natCast]

private theorem threshold_le (p : ℕ × ℕ) : threshold r a p ≤ U := by
  unfold threshold
  dsimp only
  split_ifs <;> simp

private theorem subset : pairs r ⊆ allPairs r := by
  intro p hp
  simp only [pairs,allPairs,Finset.mem_product,Finset.mem_range] at *
  omega

private theorem single (inj : Set.InjOn (point r a) (allPairs r)) (p : ℕ × ℕ)
    (hp : p ∈ allPairs r) :
    triples r a (some (point r a p)) = rank r a p.1 * (U / r.step * threshold r a p) := by
  unfold triples
  rw [Finset.sum_eq_single_of_mem p hp]
  · simp
  · intro q hq hne
    have hh : point r a p ≠ point r a q := fun h => hne (inj hp hq h).symm
    simp [hh]

private theorem totalMass (inj : Set.InjOn (point r a) (allPairs r))
    (hd : r.step ∣ U) (ht : 0 < total r a) :
    (∑ z ∈ (pairs r).image (point r a), triples r a (some z)) + triples r a none = U^3 := by
  rw [Finset.sum_image (inj.mono (show (pairs r : Set (ℕ × ℕ)) ⊆ allPairs r from subset r))]
  have ext : (∑ p ∈ pairs r, triples r a (some (point r a p))) =
      ∑ p ∈ allPairs r, triples r a (some (point r a p)) := by
    apply Finset.sum_subset (subset r)
    intro p hp ho
    have he : p.1 = count r := by
      simp only [pairs,allPairs,Finset.mem_product,Finset.mem_range] at *
      omega
    rw [single r a inj p hp, he, empty r a _ (by simp [bin]),zero_mul]
  rw [ext,show triples r a none = ∑ p ∈ allPairs r, rank r a p.1 *
    (U/r.step * (U-threshold r a p)) from rfl,← Finset.sum_add_distrib]
  calc
    _ = ∑ p ∈ allPairs r, rank r a p.1 * (U/r.step * U) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [single r a inj p hp, ← Nat.mul_add, ← Nat.mul_add,
        Nat.add_sub_of_le (threshold_le r a p)]
    _ = U^3 := by
      rw [allPairs,Finset.sum_product]
      simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.sum_mul,totalRanks r a ht]
      calc
        _ = (U/r.step * r.step) * U^2 := by ring
        _ = _ := by rw [Nat.div_mul_cancel hd]; ring

private theorem weighted (p : ℕ × ℕ) (ht : 0 < total r a) :
    (rank r a p.1:ℝ) * threshold r a p =
      ranks (total r a) (cumul r a p.1) (bin r a p.1) *
        coins r.step (bin r a p.1) (word r a (point r a p)) := by
  have hh : (rank r a p.1:ℝ) = ranks (total r a) (cumul r a p.1) (bin r a p.1) := by
    rw [rank,Nat.cast_sub (mono r a _),cut,cut,ceiling _ _ ht,ceiling _ _ ht,
      cstep,Nat.cast_add,ranks]
  rw [← hh]
  by_cases hw : bin r a p.1 = 0
  · rw [empty r a _ hw,Nat.cast_zero,zero_mul,zero_mul]
  · simp only [threshold,ite_eq_right hw,coins]
    split
    · rw [uc]
    · rw [Nat.cast_min,ceiling _ _ (Nat.pos_of_ne_zero hw),uc]

theorem atoms : Atoms := by
  have layout := FiniteBins.layout
  intro b hb c hc
  obtain ⟨hm, hd, ht, _, he, inj, _⟩ := layout b hb c hc
  dsimp only
  rw [← he]
  have hu : 0 < u := by unfold u; positivity
  refine ⟨?_,?_,Finset.image_mono _ (subset b),?_,?_⟩
  · have h := congrArg (Nat.cast (R:=ℝ)) (totalMass b c inj hd ht)
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_sum,uc] at h
    unfold X atom
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [eq_sub_iff_add_eq,← add_mul,h,mul_inv_cancel₀ (by positivity)]
  · intro hs
    simp [atom,triples,threshold,hs]
  · intro z hz ho
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    have he : p.1 = count b := by
      have hn : p ∉ pairs b := fun h => ho (Finset.mem_image_of_mem _ h)
      simp only [allPairs,pairs,Finset.mem_product,Finset.mem_range] at hp hn
      omega
    rw [X,atom,single b c inj _ hp,he,empty b c _ (by simp [bin]),zero_mul,Nat.cast_zero,zero_div]
  · intro p hp
    rw [X,atom,single b c inj _ (subset b hp),Nat.cast_mul,Nat.cast_mul]
    have hv : ((U / b.step : ℕ):ℝ)*b.step = u := by
      rw [← uc]; exact_mod_cast Nat.div_mul_cancel hd
    calc
      _ = ((U / b.step : ℕ):ℝ)*b.step * (total b c:ℝ) *
          ((rank b c p.1:ℝ) * threshold b c p) / u^2 := by field_simp
      _ = _ := by rw [hv,weighted b c p ht]; field_simp

end BlockCounts
end

section
open DyadicRows FiniteBins BlockCounts ScaleBounds DensityBounds
namespace RowChecks

/-- Grid centers are zero. Narrow rows admit every integer Q64.64 numerator. -/
def Checks : Prop :=
  ∀ r ∈ rows, ∀ a : ℤ, (r.kind = 0 → a = 0) →
    gaussianUpper (positions r a) (X r a) (atom r a none) (width r) a ≤
      ENNReal.ofReal (1/2^50 - 1/2^72)

open PointBounds IdealWindow WordMass
set_option maxHeartbeats 1200000

theorem checks : Checks := by
  have cmp := PointBounds.comparison
  have acc := ScaleBounds.accurate
  have layout := FiniteBins.layout
  have atoms := BlockCounts.atoms
  have win := IdealWindow.window
  intro r hr a ha
  obtain ⟨_,ps,hσ,hs,hv,_,wordOK⟩ := acc r hr
  obtain ⟨_,_,ht,hT,he,_,offset⟩ := layout r hr a ha
  obtain ⟨hsum,hu,hsub,hout,hx⟩ := atoms r hr a ha
  obtain ⟨hc,hd,tail,ht0,hm,htail⟩ := win r hr a
  have hp : 0 < u := by unfold u; positivity
  have hn (z : Option ℤ) : 0 ≤ atom r a z := by unfold atom; positivity
  refine cmp r hr (active a (length r)) (positions r a) (X r a) (rawDistance a) a
    (atom r a none) (total r a) (width r) tail (by linarith)
    (by rw [hv,mul_assoc,hσ]) (hn _) (fun _ _ => hn _) hsum hu
    (by exact_mod_cast ht) (by exact_mod_cast hT) hsub hout hc hd ?_ ht0 hm htail
  intro z hz
  rw [← he] at hz
  obtain ⟨p, hpr, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hw,hnear,hstep⟩ := offset p hpr
  let y := point r a (p.1,0)
  let x := point r a p
  obtain ⟨hy,gy,ey⟩ := wordOK a y
  obtain ⟨_,gx,ex⟩ := wordOK a x
  refine ⟨cumul r a p.1,bin r a p.1,word r a x,Nat.cast_nonneg _,Nat.cast_nonneg _,
    by rw [hw]; exact hy, Nat.cast_nonneg _,fun h => by rw [hw,hstep h],
    hx p hpr,?_,ex⟩
  rw [hw]
  have hle : weight (width r) a x ≤ weight (width r) a y := by
    rw [gx,gy,bell,bell,Real.exp_le_exp]
    have h0 : 0 ≤ rawDistance a y := abs_nonneg _
    have hd' := div_le_div_of_nonneg_right hnear ps.le
    exact neg_le_neg (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg h0 ps.le) hd' 2) (by norm_num))
  have h1 := mul_le_mul_of_nonneg_right hle (sq_nonneg u)
  have h2 := mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg (α:=ℝ) r.delta)
  change weight _ a x * u^2 - (word r a y:ℝ) * u ≤ 143*u + r.delta*rawDistance a x
  linarith only [h1,h2,(abs_le.mp ey).1]

end RowChecks
end

section
open DyadicRows ScaleBounds FiniteBins BlockCounts DensityBounds
namespace DyadicProfiles

/-- Only raw, half and step enter the cumulative, rank and position formulas.
The other slots of this table are deliberately blank. -/
def table (raw : ℕ) : Row :=
  let narrow := raw/U < 8
  let half := if narrow then 12 * (raw/U+1) else 24
  let shift := if narrow then 0 else Nat.log2 (raw/U)
  ⟨0,0,0,0,0,0,0,0,0,raw,0,0,0,0,half,2^shift,0,0,0,0,0⟩

def upper (raw : ℕ) (s : ℝ) (a : ℤ) :=
  let t := table raw
  gaussianUpper (positions t a) (X t a) (atom t a none) s a

def std (b : ℕ) : ℚ := (b+1:ℚ) * Practical.trapdoorStdDev
def norm (b i : ℕ) := ∑ j ∈ Finset.range (i+1), b^(2*j)
def root (b i : ℕ) := Nat.sqrt (norm b i * U * U)

def gadgetSigma (b D q j : ℕ) :=
  let s := ⌊(std b:ℝ) * U⌋₊
  if j = 0 then s * root b (D-1) / U / q
  else (s * root b (j-1) / U) * U / root b j

def gpvWidth (b D q j : ℕ) :=
  let s := Real.sqrt (2 * Real.pi) * (std b:ℝ)
  if j = 0 then s * Real.sqrt (norm b (D-1)) / q
  else s * Real.sqrt (norm b (j-1)) / Real.sqrt (norm b j)

/-- All Q64.64 numerators are allowed for GPV, covering the truncated
lift and conditional centers for every coefficient and previous draw. -/
structure RawChecks (b D : ℕ) (qs : List ℕ) : Prop where
  grid : upper (2^(48+64)) (Real.sqrt (2 * Real.pi) * 2^48) 0 ≤
    ENNReal.ofReal (1/2^50 - 1/2^72)
  rounding : ∀ a, upper ⌊(Practical.trapdoorStdDev:ℝ) * U⌋₊
    (Real.sqrt (2 * Real.pi) * (Practical.trapdoorStdDev:ℝ)) a ≤ ENNReal.ofReal (1/2^50 - 1/2^72)
  digit : ∀ q ∈ qs, ∀ j < D, ∀ a : ℤ,
    upper (gadgetSigma b D q j) (gpvWidth b D q j) a ≤ ENNReal.ofReal (1/2^50 - 1/2^72)

def covered (p : Practical.Params) := RawChecks p.betaG p.digitsPerLimb p.qPrimes

def Three : Prop :=
  covered Practical.small ∧ covered Practical.smallNoisy ∧ covered Practical.calendar

open RowChecks
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 500

private def c : Nat := 5154369773525533

private def rawGPV (b D q j : Nat) :=
  let s := (b+1)*c*2^14
  if j = 0 then s * root b (D-1) / U / q
  else (s * root b (j-1) / U) * U / root b j

private def matchesRow (r : Row) :=
  let b := r.base
  let D := r.places
  let q := r.prime
  let j := r.place
  let w := (b+1)*c
  let x := if j = 0 then DyadicProfiles.norm b (D-1) else DyadicProfiles.norm b (j-1)
  let y := if j = 0 then q^2 else DyadicProfiles.norm b j
  decide ((table r.raw).half = r.half ∧ (table r.raw).step = r.step ∧ 0 < r.d) &&
  if r.kind = 0 then decide (r.raw = 2^112 ∧ r.n = 2^96*r.d)
  else if r.kind = 1 then decide (r.raw = c*2^14 ∧ r.n*2^100 = c^2*r.d)
  else decide (r.raw = rawGPV b D q j ∧ 0 < y ∧ r.n*2^100*y = w^2*x*r.d)

private theorem matched : rows.all matchesRow = true := by decide +kernel

private theorem swap (r t : Row) (a : ℤ) (s : ℝ)
    (e : t.raw = r.raw) (h : t.half = r.half) (m : t.step = r.step) :
    gaussianUpper (positions t a) (X t a) (atom t a none) s a =
    gaussianUpper (positions r a) (X r a) (atom r a none) s a := by
  cases t
  cases r
  dsimp only at e h m
  subst_vars
  rfl

private theorem tr : (Practical.trapdoorStdDev:ℝ) = (c:ℝ)/2^50 := by
  norm_num [Practical.trapdoorStdDev,c]

private theorem st (b : ℕ) : (std b:ℝ) = ((b:ℝ)+1)*c/2^50 := by
  simp only [std,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,tr]
  ring

private theorem floorStd (b : ℕ) : ⌊(std b:ℝ)*U⌋₊ = (b+1)*c*2^14 := by
  rw [st,show (((b:ℝ)+1)*c/2^50) * U = (((b+1)*c*2^14:ℕ):ℝ) by
    unfold U; push_cast; ring, Nat.floor_natCast]

private theorem variance {n d x y w : ℕ} (hd : 0 < d) (hy : 0 < y)
    (h : n*2^100*y = w^2*x*d) :
    Real.sqrt ((n:ℝ)/d) = (w:ℝ)/2^50 * Real.sqrt x / Real.sqrt y := by
  have pd : (0:ℝ) < d := by exact_mod_cast hd
  have py : (0:ℝ) < y := by exact_mod_cast hy
  have he : (n:ℝ)*2^100*y = (w:ℝ)^2*x*d := by exact_mod_cast h
  rw [← Real.sqrt_sq (show 0 ≤ (w:ℝ)/2^50 by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp
  linarith only [he]

private theorem result (checked : Checks) (r : Row) (hr : r ∈ rows) (a : ℤ)
    (ha : r.kind = 0 → a = 0) :
    upper r.raw (width r) a ≤ ENNReal.ofReal (1/2^50 - 1/2^72) := by
  have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp matched r hr)
  obtain ⟨h1,h2,_⟩ := of_decide_eq_true h.1
  exact (swap r (table r.raw) a (width r) rfl h1 h2).le.trans (checked r hr a ha)

private theorem profileCheck (checked : Checks) (b D : ℕ) (qs : List ℕ) (l : List Row)
    (hs : l.map key = schedule b D qs) (hl : ∀ r ∈ l, r ∈ rows) : RawChecks b D qs := by
  have mem (k : ℕ × ℕ × ℕ × ℕ × ℕ) (hk : k ∈ schedule b D qs) :
      ∃ r ∈ rows, key r = k := by
    rw [← hs] at hk
    obtain ⟨r,h,e⟩ := List.mem_map.mp hk
    exact ⟨r,hl r h,e⟩
  constructor
  · obtain ⟨r,hr,hk⟩ := mem (0,0,0,0,0) (by simp [schedule])
    have h0 : r.kind = 0 := congrArg Prod.fst hk
    have hm := List.all_eq_true.mp matched r hr
    simp only [matchesRow,h0,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hm
    obtain ⟨⟨_,_,pd⟩,he,hn⟩ := hm
    have hx : sigma r = 2^48 := by
      have hd : (0:ℝ) < r.d := by exact_mod_cast pd
      unfold sigma
      rw [hn,Nat.cast_mul,mul_div_cancel_right₀ _ hd.ne']
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
    have h := result checked r hr 0 (fun _ => rfl)
    rw [he,width,hx] at h
    exact h
  · intro a
    obtain ⟨r,hr,hk⟩ := mem (1,0,0,0,0) (by simp [schedule])
    have h1 : r.kind = 1 := congrArg Prod.fst hk
    have hm := List.all_eq_true.mp matched r hr
    simp only [matchesRow,h1,one_ne_zero,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hm
    obtain ⟨⟨_,_,pd⟩,he,hn⟩ := hm
    have hx : sigma r = (Practical.trapdoorStdDev:ℝ) := by
      rw [tr]
      have h := variance (n:=r.n) (x:=1) (w:=c) pd (show 0 < 1 by decide) (by simpa using hn)
      simpa [sigma] using h
    have hf : ⌊(Practical.trapdoorStdDev:ℝ)*U⌋₊ = c*2^14 := by
      simpa only [std,Nat.cast_zero,zero_add,one_mul] using floorStd 0
    have h := result checked r hr a (by omega)
    rw [he,width,hx] at h
    rw [hf]
    exact h
  · intro q hq j hj a
    have hk : (2,b,D,q,j) ∈ schedule b D qs := by
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      exact ⟨q,hq,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
    obtain ⟨r,hr,he⟩ := mem _ hk
    simp only [key, Prod.mk.injEq] at he
    obtain ⟨h2,hb,hD,hq',hj'⟩ := he
    have hm := List.all_eq_true.mp matched r hr
    simp only [matchesRow,h2,hb,hD,hq',hj',show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,
      ↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hm
    obtain ⟨⟨_,_,pd⟩,hrw,hy,hn⟩ := hm
    have hx : width r = gpvWidth b D q j := by
      have hv := variance pd hy hn
      unfold width sigma gpvWidth
      rw [hv,st,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      split <;> simp only [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)] <;> ring
    have hf : gadgetSigma b D q j = rawGPV b D q j := by unfold gadgetSigma; rw [floorStd]; rfl
    have h := result checked r hr a (by omega)
    rw [hrw,hx] at h
    rw [hf]
    exact h

theorem three : Three := by
  have cert := DyadicRows.certified
  have h := RowChecks.checks
  exact ⟨profileCheck h _ _ _ small cert.1
      (fun _ ha => List.mem_append_left _ (List.mem_append_left _ ha)),
    profileCheck h _ _ _ smallNoisy cert.2.1
      (fun _ ha => List.mem_append_left _ (List.mem_append_right _ ha)),
    profileCheck h _ _ _ calendar cert.2.2.1 (fun _ ha => List.mem_append_right _ ha)⟩

end DyadicProfiles
end

end
end AdvancedEncryption.ExpLUT.ScalarCertificate
