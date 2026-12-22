import PE.ExpLUT.Practical.Scalar.Bounds

/-! Exponential floors, the fixed-point fold and reciprocal rounding. -/
namespace AdvancedEncryption.ExpLUT.ScalarCertificate
noncomputable section

section
namespace FactorWords
open DyadicRows PointBounds

def factor (i : Nat) := factors[i]?.getD 0

/-- The actual Q0.64 word lies in the unique unit interval bracketing
the exponential at the exact exponent of bit i. -/
def Floors : Prop :=
  ∀ i : Nat, i < 70 →
    (factor i : ℝ) ≤ u * Real.exp (-(2^i / u)) ∧
    u * Real.exp (-(2^i / u)) < (factor i : ℝ) + 1

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000

private def scale : Nat := 2^400
private def endpt (c : Nat) : Nat → Nat
  | 0 => scale - 2^200 + c
  | i+1 => let a := endpt c i; a*a / scale + c

private theorem divB (n : Nat) :
    ((n / scale : Nat):ℝ) * scale ≤ n ∧
    (n:ℝ) < (((n / scale : Nat):ℝ) + 1) * scale := by
  have h : 0 < scale := by decide +kernel
  exact ⟨by exact_mod_cast Nat.div_mul_le_self n scale, by
    exact_mod_cast (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (n / scale))⟩

private theorem bracket (i : Nat) :
    (endpt 0 i:ℝ) ≤ scale * Real.exp (-(2^i / 2^200)) ∧
    (scale:ℝ) * Real.exp (-(2^i / 2^200)) ≤ endpt 1 i := by
  induction i with
  | zero =>
    have h := Real.abs_exp_sub_one_sub_id_le (x := -(1 / 2^200)) (by norm_num)
    have l := Real.add_one_le_exp (-(1 / 2^200))
    norm_num [endpt, scale]
    constructor <;> linarith only [l, (abs_le.mp h).2]
  | succ i ih =>
    have hs : (0:ℝ) < scale := by unfold scale; positivity
    rw [show -((2:ℝ)^(i+1) / 2^200) = -(2^i/2^200) + -(2^i/2^200) by ring,
      Real.exp_add]
    constructor
    · apply le_of_mul_le_mul_right _ hs
      have h := (divB (endpt 0 i * endpt 0 i)).1
      rw [endpt, Nat.add_zero]
      push_cast at h
      exact h.trans (by nlinarith only [mul_self_le_mul_self (Nat.cast_nonneg _) ih.1])
    · apply le_of_mul_le_mul_right _ hs
      have h := (divB (endpt 1 i * endpt 1 i)).2
      rw [endpt, Nat.cast_add, Nat.cast_one]
      push_cast at h
      exact le_trans (by nlinarith only [mul_self_le_mul_self (by positivity) ih.2]) h.le

private def test (i : Nat) :=
  decide (factor i * scale ≤ 2^64 * endpt 0 (i+136) ∧
    2^64 * endpt 1 (i+136) < (factor i + 1) * scale)

private theorem tests : (List.range 70).all test = true := by decide +kernel

theorem floors : Floors := by
  intro i hi
  have ht := List.all_eq_true.mp tests i (List.mem_range.mpr hi)
  obtain ⟨ha,hb⟩ := of_decide_eq_true ht
  have hl : (factor i:ℝ) * scale ≤ u * endpt 0 (i+136) := by unfold u; exact_mod_cast ha
  have hh : u * endpt 1 (i+136) < ((factor i:ℝ)+1) * scale := by unfold u; exact_mod_cast hb
  have h := bracket (i+136)
  rw [show (2:ℝ)^(i+136) / 2^200 = 2^i/u by unfold u; rw [pow_add]; ring] at h
  have hs : (0:ℝ) < scale := by unfold scale; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  constructor
  · apply le_of_mul_le_mul_right _ hs
    linarith only [hl, mul_le_mul_of_nonneg_left h.1 hu]
  · apply lt_of_mul_lt_mul_right _ hs.le
    linarith only [hh, mul_le_mul_of_nonneg_left h.2 hu]

end FactorWords
end

section
open DyadicRows PointBounds FactorWords
namespace WordMass

def bits (a k : ℕ) :=
  (List.range k).foldl (fun w i =>
    if a.testBit i then w * factor i / U else w) (U-1)

def mass (t : ℕ) :=
  if t ≥ 10 * U then 0 else bits (t*t/U/2) 70

noncomputable def bell (x : ℝ) := Real.exp (-(x^2 / 2))

def Estimate : Prop :=
  (∀ t : ℕ, (mass t:ℝ) ≤ u ∧ |(mass t:ℝ) - u * bell (t/u)| ≤ 142) ∧
  (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |bell x - bell y| ≤ |x-y|) ∧
  Real.exp (-72) ≤ 1/2^100

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

private theorem up : 0 < u := by unfold u; positivity
private theorem uc : (U:ℝ) = u := by norm_num [U,u]

private theorem divfloor (n d : ℕ) (hd : 0 < d) :
    ((n/d:ℕ):ℝ)*d ≤ n ∧ (n:ℝ) < (((n/d:ℕ):ℝ)+1)*d :=
  ⟨by exact_mod_cast Nat.div_mul_le_self n d, by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/d))⟩

private theorem step {w f : ℕ} {x y e : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : (w:ℝ) ≤ u*x) (hh : u*x ≤ w + e)
    (hf : (f:ℝ) ≤ u*y) (hf' : u*y < f + 1) :
    ((w*f/U:ℕ):ℝ) ≤ u*(x*y) ∧ u*(x*y) ≤ ((w*f/U:ℕ):ℝ) + (e+2) := by
  have hd := divfloor (w*f) U (by decide)
  rw [uc, Nat.cast_mul] at hd
  have hw : (w:ℝ) ≤ u := h.trans (mul_le_of_le_one_right up.le hx')
  have he : 0 ≤ e := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ up
    nlinarith only [hd.1, mul_le_mul h hf (Nat.cast_nonneg _) (mul_nonneg up.le hx)]
  · apply le_of_mul_le_mul_right _ up
    linarith only [hd.2, mul_le_mul_of_nonneg_right hh (mul_nonneg up.le hy),
      mul_le_mul_of_nonneg_left hf'.le (Nat.cast_nonneg w), hw,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right up.le hy') he]

private theorem word (hf : Floors) (a k : ℕ) (hk : k ≤ 70) :
    let x := Real.exp (-(((a % 2^k : ℕ):ℝ)/u))
    (bits a k:ℝ) ≤ u*x ∧ u*x ≤ (bits a k:ℝ) + (1+2*k) := by
  induction k with
  | zero =>
    norm_num [bits,U,u,Nat.mod_one]
  | succ k ih =>
    specialize ih (by omega)
    dsimp only at ih ⊢
    have hbits : bits a (k+1) = if a.testBit k then bits a k * factor k / U else bits a k := by
      simp [bits,List.range_succ]
    rw [hbits, Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2^k) with h|h
    · simp [h]
      exact ⟨ih.1, by linarith only [ih.2]⟩
    · simp only [h, mul_one, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_succ, add_div, neg_add, Real.exp_add]
      have p := hf k hk
      have q := step (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) up.le))) (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by positivity) up.le)))
        ih.1 ih.2 p.1 p.2
      exact ⟨q.1, by linarith only [q.2]⟩

private theorem diff {x y : ℝ} :
    Real.exp (-x) - Real.exp (-y) ≤ (y-x)*Real.exp (-x) := by
  have p := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show x-y + -x = -y by ring] at p
  linarith

private theorem lip {x y : ℝ} (_hx : 0 ≤ x) (h : x ≤ y) : bell x - bell y ≤ y-x := by
  have hb : bell x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  by_cases hd : 1 ≤ y-x
  · have hp : 0 < bell y := Real.exp_pos _
    linarith
  have hh : (x+y)/2 * bell x ≤ 1 := by
    rw [bell, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (x^2/2), sq_nonneg (x-1)]
  unfold bell at *
  exact (diff (x:=x^2/2) (y:=y^2/2)).trans
    (by linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)])

private theorem decay (h : Floors) (n : ℕ) : Real.exp (-(n:ℝ)) ≤ (3/8:ℝ)^n := by
  have he := (h 64 (by decide)).2
  have hh : factor 64 = 6786177901268885274 := by decide +kernel
  rw [hh] at he
  norm_num [u] at he
  rw [show -(n:ℝ) = n * (-1:ℝ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) n

theorem estimate : Estimate := by
  have hf := FactorWords.floors
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hu := up
    have hp : 0 ≤ u * bell (t/u) := mul_nonneg hu.le (Real.exp_pos _).le
    unfold mass
    split
    next h =>
      have hd : 10*u ≤ (t:ℝ) := by rw [← uc]; exact_mod_cast h
      have hq : 10 ≤ (t:ℝ)/u := (le_div_iff₀ hu).mpr hd
      have he : bell (t/u) ≤ Real.exp (-50) := Real.exp_le_exp.mpr (by nlinarith)
      have hh := decay hf 50
      norm_num at hh
      have hle : u * bell (t/u) ≤ 142 := by
        unfold u at *
        linarith only [he,hh]
      push_cast
      exact ⟨hu.le, by rw [abs_le]; constructor <;> linarith⟩
    next h =>
      let a := t*t/U/2
      have ha : a < 2^70 := by
        unfold a
        rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by decide : 0 < U*2)]
        have hh := Nat.mul_self_lt_mul_self (lt_of_not_ge h)
        norm_num [U] at hh ⊢
        omega
      have hw := word hf a 70 le_rfl
      dsimp only at hw
      rw [Nat.mod_eq_of_lt ha] at hw
      have hd := divfloor (t*t) (U*2) (by decide)
      rw [← Nat.div_div_eq_div_mul, Nat.cast_mul, uc, Nat.cast_ofNat, Nat.cast_mul] at hd
      change (a:ℝ)*(u*2) ≤ (t:ℝ)*t ∧ (t:ℝ)*t < (a+1:ℝ)*(u*2) at hd
      have hy : (a:ℝ)/u ≤ ((t:ℝ)/u)^2/2 := by field_simp; nlinarith only [hd.1]
      have hz : ((t:ℝ)/u)^2/2 ≤ (a:ℝ)/u + 1/u := by field_simp; nlinarith only [hd.2]
      have hm := Real.exp_le_exp.mpr (neg_le_neg hy)
      have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg a) hu.le))
      have hg := (diff (x:=(a:ℝ)/u) (y:=((t:ℝ)/u)^2/2)).trans
        (mul_le_of_le_one_right (sub_nonneg.mpr hy) hh)
      have hq := mul_le_mul_of_nonneg_left (hg.trans (show _ ≤ 1/u by linarith only [hz])) hu.le
      rw [mul_one_div_cancel hu.ne'] at hq
      change (bits a 70:ℝ) ≤ u ∧ |(bits a 70:ℝ) - u*Real.exp (-(((t:ℝ)/u)^2/2))| ≤ 142
      norm_num only [Nat.cast_ofNat] at hw
      exact ⟨hw.1.trans (mul_le_of_le_one_right hu.le hh), by
        rw [abs_le]; constructor <;> linarith only [hw.1,hw.2,hq,mul_le_mul_of_nonneg_left hm hu.le]⟩
  · intro x y hx hy
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr
        (show bell y ≤ bell x from Real.exp_le_exp.mpr (by nlinarith)))]
      linarith [lip hx h]
    · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr
        (show bell x ≤ bell y from Real.exp_le_exp.mpr (by nlinarith)))]
      linarith [lip hy h]
  · have hp := decay hf 72
    norm_num at hp ⊢
    linarith

end WordMass
end

section
open DyadicRows PointBounds WordMass DensityBounds
namespace ScaleBounds

noncomputable def sigma (r : Row) := Real.sqrt ((r.n:ℝ) / r.d)
noncomputable def width (r : Row) := Real.sqrt (2 * Real.pi) * sigma r
noncomputable def rawDistance (a z : ℤ) := |(z:ℝ) - a/u|

def raw (a z : ℤ) := (z * U - a).natAbs

def word (r : Row) (a z : ℤ) := mass (raw a z * (U^2 / r.raw) / U)

def Accurate : Prop :=
  ∀ r ∈ rows,
    0 < r.d ∧ 0 < sigma r ∧ (sigma r)^2 * r.d = r.n ∧
    8 ≤ width r ∧ (width r)^2 = 2 * Real.pi * (sigma r)^2 ∧
    12 * sigma r ≤ length r ∧
    ∀ a z : ℤ, (word r a z:ℝ) ≤ u ∧
      weight (width r) a z = bell (rawDistance a z / sigma r) ∧
      |(word r a z:ℝ) * u - weight (width r) a z * u^2| ≤ 143*u + r.delta * rawDistance a z

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 500

private theorem up : 0 < u := by unfold u; positivity
private theorem uc : (U:ℝ) = u := by norm_num [U,u]

private theorem deltaB {r : Row} {x : Nat} (pos : 0 < x) (h : reciprocal r x = true) :
    |(r.inv:ℝ) - u / (x/2^160)| ≤ (r.delta:ℝ) / u := by
  unfold reciprocal at h
  obtain ⟨hl,hh⟩ := of_decide_eq_true h
  have h1 : (r.inv:ℝ)*x*u ≤ u^2 * 2^160 + r.delta * (x:ℝ) := by rw [← uc]; exact_mod_cast hl
  have h2 : u^2 * 2^160 ≤ (r.inv:ℝ)*x*u + r.delta * (x:ℝ) := by rw [← uc]; exact_mod_cast hh
  have hx : (0:ℝ) < x := by exact_mod_cast pos
  have hu := up
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [h1,h2]

private theorem raw_eq (a z : ℤ) : (raw a z:ℝ) = rawDistance a z * u := by
  rw [rawDistance, ← abs_of_pos up, ← abs_mul, sub_mul, abs_of_pos up, div_mul_cancel₀ _ up.ne', ← uc]
  unfold raw
  norm_cast
  simp

private theorem approx (r : Row) (a z : ℤ) (e : Estimate)
    (ps : 0 < sigma r) (hi : r.inv = U^2 / r.raw)
    (hδ : |(r.inv:ℝ) - u / sigma r| ≤ (r.delta:ℝ) / u) :
    |(word r a z:ℝ) * u - bell (rawDistance a z / sigma r) * u^2| ≤ 143*u + r.delta * rawDistance a z := by
  have hu := up
  let t := raw a z * r.inv / U
  have hd : 0 ≤ rawDistance a z := abs_nonneg _
  have hh : |(t:ℝ) - rawDistance a z * r.inv| ≤ 1 := by
    have hp : 0 < U := by decide
    have h1 : (t:ℝ)*u ≤ (raw a z:ℝ)*r.inv := by
      rw [← uc]; exact_mod_cast (Nat.div_mul_le_self (raw a z * r.inv) U)
    have h2 : (raw a z:ℝ)*r.inv < ((t:ℝ)+1)*u := by
      rw [← uc]; exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self t)
    rw [raw_eq] at h1 h2
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ hu <;> linarith only [h1,h2,hu]
  have hc := mul_le_mul_of_nonneg_left hδ hd
  rw [← abs_of_nonneg hd, ← abs_mul, abs_of_nonneg hd, mul_sub] at hc
  have ht := (abs_sub_le (t:ℝ) (rawDistance a z * r.inv) (rawDistance a z * (u/sigma r))).trans
    (add_le_add hh hc)
  have hb := e.2.1 ((t:ℝ)/u) (rawDistance a z / sigma r) (by positivity) (by positivity)
  have hb' := mul_le_mul_of_nonneg_left hb hu.le
  rw [← abs_of_pos hu, ← abs_mul, ← abs_mul, abs_of_pos hu, mul_sub, mul_sub,
    mul_div_cancel₀ _ hu.ne', show u * (rawDistance a z / sigma r) = rawDistance a z * (u/sigma r) by ring] at hb'
  have hw := (abs_sub_le (mass t:ℝ) (u * bell (t/u)) (u * bell (rawDistance a z/sigma r))).trans
    (add_le_add (e.1 t).2 (hb'.trans ht))
  have h := mul_le_mul_of_nonneg_right hw hu.le
  rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu, sub_mul,
    show u * bell (rawDistance a z / sigma r) * u = bell (rawDistance a z / sigma r) * u^2 by ring] at h
  unfold word
  rw [← hi]
  refine h.trans ?_
  field_simp
  linarith

theorem accurate : Accurate := by
  have cert := DyadicRows.certified
  have e := WordMass.estimate
  intro r hr
  have hc := cert.2.2.2.2.2.2 r hr
  simp only [check, Bool.and_eq_true, arithmetic, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_, ar⟩, rl⟩, rh⟩, _⟩ := hc
  obtain ⟨_,pd,_,pl,hi,hl,hh,_,hw,hw',hL,_⟩ := ar
  have hd : (0:ℝ) < r.d := by exact_mod_cast pd
  have hlo : (0:ℝ) < r.lo := by exact_mod_cast pl
  have hσ : sigma r ^ 2 * r.d = (r.n:ℝ) := by
    unfold sigma
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hd.ne']
  have hp : 0 ≤ sigma r := Real.sqrt_nonneg _
  have lo : (r.lo:ℝ)/2^160 ≤ sigma r := by
    have h1 : (r.lo:ℝ)^2 * r.d ≤ (r.n:ℝ) * 2^320 := by exact_mod_cast hl
    apply le_of_sq_le_sq _ hp
    apply le_of_mul_le_mul_right _ hd
    linarith only [h1,hσ]
  have high : sigma r ≤ (r.hi:ℝ)/2^160 := by
    have h1 : (r.n:ℝ) * 2^320 ≤ (r.hi:ℝ)^2 * r.d := by exact_mod_cast hh
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ hd
    linarith only [h1,hσ]
  have ps := lt_of_lt_of_le (by positivity : 0 < (r.lo:ℝ)/2^160) lo
  have hwid : width r ^ 2 = 2 * Real.pi * sigma r ^ 2 := by
    unfold width
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have he : 8 ≤ width r := by
    have h1 : (r.s:ℝ)^2 * r.d ≤ 6 * r.n * 2^320 := by exact_mod_cast hw
    have h2 : (8:ℝ) * 2^160 ≤ r.s := by exact_mod_cast hw'
    have h3 : (8:ℝ)^2 ≤ 6 * sigma r ^ 2 := by
      apply le_of_mul_le_mul_right _ hd
      linarith only [h1,hσ,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2) hd.le]
    apply le_of_sq_le_sq _ (show 0 ≤ width r by unfold width; positivity)
    rw [hwid]
    exact h3.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (sq_nonneg _))
  refine ⟨pd,ps,hσ,he,hwid,?_,?_⟩
  · have h : (12:ℝ)*r.hi ≤ (length r:ℝ)*2^160 := by exact_mod_cast hL
    linarith only [h,high]
  intro a z
  have hhi : 0 < r.hi := by
    exact_mod_cast (show (0:ℝ) < r.hi by linarith only [ps,high])
  have hδ : |(r.inv:ℝ) - u / sigma r| ≤ (r.delta:ℝ)/u := by
    rw [abs_le]
    have h1 := (abs_le.mp (deltaB pl rl)).1
    have h2 := (abs_le.mp (deltaB hhi rh)).2
    constructor
    · linarith only [h1,div_le_div_of_nonneg_left up.le (by positivity) lo]
    · linarith only [h2,div_le_div_of_nonneg_left up.le ps high]
  have hb : weight (width r) a z = bell (rawDistance a z / sigma r) := by
    unfold weight bell rawDistance u
    rw [div_pow, sq_abs, hwid]
    congr 1
    field_simp
  exact ⟨(e.1 _).1,hb,by rw [hb]; exact approx r a z e ps hi hδ⟩

end ScaleBounds
end

end
end AdvancedEncryption.ExpLUT.ScalarCertificate
