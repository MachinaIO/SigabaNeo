import SigabaNeoStd.Lattices.GPU.Trapdoor.Compare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Marked

/-!
# From integer sampler inputs to the binary64 comparison

The endpoints are computed from exactly the unsigned words supplied by
the white, gadget and refinement kernels. Each extra limb uses a power-of-two
rescaling and a directed addition. The upper and lower
reciprocals use the opposite endpoints of the denominator product.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX

set_option exponentiation.threshold 512

open Lachesis.Float
open Lachesis (AluOp)

theorem inRange_nat (n : ℕ) (hn : n < 2^64) : InRange n := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · left; simp
  right
  have u : (n:ℝ) < 2^64 := by exact_mod_cast hn
  have l : (1:ℝ) ≤ n := by exact_mod_cast hp
  exact ⟨(div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans l,
    u.le.trans (pow_le_pow_right₀ (by norm_num) (by decide))⟩

def fromWord (m : Mode) (n : ℕ) :=
  (AluOp.fcvt (.int 64 false) f64 1 1 m false false false).apply [n]

theorem fromWord_eq {n : ℕ} (hn : n < 2^64) :
    Pair (fromWord .rm n, fromWord .rp n) (down n, up n) := by
  have e : (n:ℝ) / (1:ℕ) * (2:ℝ)^(0:ℤ) = n := by simp
  have r := directed_round n 1 0 (by decide) (by rw [e]; exact inRange_nat n hn)
  rw [e] at r
  have ex : (Lachesis.CvtSrc.int 64 false).ex false n = .num false n 1 0 := by
    change Ex.num (decide (((n % 2^64 : ℕ) : ℤ) < 0)) (n % 2^64 : ℕ) 1 0 = _
    rw [Nat.mod_eq_of_lt hn]
    simp
  obtain ⟨⟨s, hs, es⟩, ⟨t, ht, et⟩⟩ := r
  simp only [Pair, fromWord, AluOp.apply, AluOp.lanes, show List.range 1 = [0] by rfl]
  simpa [ex, Lachesis.cvtFtz, hs, ht] using And.intro es et

theorem add {a b : ℕ} {x y : ℝ} (ha : Represents false a x)
    (hb : Represents false b y) (h : InRange (x+y)) :
    Represents false ((alu .add .rm).apply [a,b]) (down (x+y)) ∧
    Represents false ((alu .add .rp).apply [a,b]) (up (x+y)) := by
  obtain ⟨s,e,he,rfl⟩ := ha
  obtain ⟨t,f,hf,rfl⟩ := hb
  let g := min e f
  let v := Ex.over false s 1 (e-g) + Ex.over false t 1 (f-g)
  have hv : 0 ≤ v := by unfold v Ex.over; simp; positivity
  have val : (v:ℝ)*2^g = (s:ℝ)*2^e + (t:ℝ)*2^f := by
    unfold v
    rw [Int.cast_add, add_mul, over false _ (min_le_left _ _), over false _ (min_le_right _ _)]
    simp
  refine directed (n := v.natAbs) (q := g) ?_ ?_ h
  · intro m
    simp only [List.map_cons, List.map_nil, he, hf, Arith.eval, Ex.add]
    change Ex.num (if v = 0 then false else decide (v < 0)) v.natAbs 1 g = _
    rw [decide_eq_false (not_lt.mpr hv), ite_self]
  · rw [Nat.cast_natAbs, abs_of_nonneg hv]
    exact val.symm

theorem reciprocal {a : ℕ} {x : ℝ} (ha : Represents false a x)
    (hx : 0 < x) (h : InRange (1/x)) :
    Represents false ((alu .div .rm).apply [0x3ff0000000000000,a]) (down (1/x)) ∧
    Represents false ((alu .div .rp).apply [0x3ff0000000000000,a]) (up (1/x)) := by
  obtain ⟨s,e,he,rfl⟩ := ha
  have sp : s ≠ 0 := by intro t; simp [t] at hx
  have h0 : (↑(2^52:ℕ):ℝ) / s * 2^((-52:ℤ)-e) = 1 / (s*2^e) := by
    rw [zpow_sub₀ (by norm_num)]
    norm_num
    ring
  have t := directed_round (2^52) s ((-52:ℤ)-e) (Nat.pos_of_ne_zero sp) (by rwa [h0])
  rw [h0] at t
  obtain ⟨⟨l,hl,el⟩,⟨r,hr,er⟩⟩ := t
  have div (m : Mode) : Arith.div.eval m ([0x3ff0000000000000,a].map (f64.ex false)) =
      .num false (2^52) s ((-52:ℤ)-e) := by
    simp [he, one, Arith.eval, Ex.div, sp]
  rw [← div .rm] at hl
  rw [← div .rp] at hr
  rw [(evaluated hl).1, (evaluated hr).1]
  exact ⟨el,er⟩

def Span (l u : ℕ) (x : ℝ) : Prop :=
  x = 0 ∨ 1 / 2^l ≤ x ∧ x ≤ 2^u

namespace Span

theorem range {l u : ℕ} {x : ℝ} (h : Span l u x) (hl : l ≤ 512) (hu : u ≤ 512) :
    InRange x :=
  h.imp_right fun t ↦ ⟨(one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hl)).trans t.1,
    t.2.trans (pow_le_pow_right₀ (by norm_num) hu)⟩

theorem prod {l u i j : ℕ} {x y : ℝ} (h : Span l u x) (g : Span i j y) :
    Span (l+i) (u+j) (x*y) := by
  rcases h with rfl | h
  · left; simp
  rcases g with rfl | g
  · left; simp
  right
  rw [pow_add, pow_add, ← one_div_mul_one_div]
  exact ⟨mul_le_mul h.1 g.1 (by positivity) ((by positivity : (0:ℝ) ≤ 1/2^l).trans h.1),
    mul_le_mul h.2 g.2 ((by positivity : (0:ℝ) ≤ 1/2^i).trans g.1) (by positivity)⟩

theorem rnd {l u : ℕ} {x : ℝ} (h : Span l u x) :
    Span (l+1) (u+1) (down x) ∧ Span (l+1) (u+1) (up x) := by
  rcases h with rfl | h
  · exact ⟨Or.inl down_zero, Or.inl up_zero⟩
  have a := Encloses.rounded ((show (0:ℝ) ≤ 1/2^l by positivity).trans h.1)
  constructor <;> right <;> rw [pow_succ, pow_succ, ← div_div] <;>
    constructor <;> linarith only [h.1, h.2, a.lower.1, a.lower.2, a.upper.1, a.upper.2]

private theorem inv {l u : ℕ} {x : ℝ} (h : Span l u x) (hx : 0 < x) :
    Span u l (1/x) := by
  obtain ⟨a,b⟩ := h.resolve_left hx.ne'
  right
  refine ⟨one_div_le_one_div_of_le hx b, ?_⟩
  simpa using one_div_le_one_div_of_le (by positivity : (0:ℝ) < 1/2^l) a

theorem int {n : ℕ} (h : n < 2^64) : Span 0 64 n := by
  rcases Nat.eq_zero_or_pos n with rfl | p
  · left; simp
  right
  rw [pow_zero, div_one]
  exact ⟨by exact_mod_cast p, by exact_mod_cast h.le⟩

theorem split {d : ℕ} (h : d < 2^128) :
    Span 1 129 (Double.split down d) ∧ Span 1 129 (Double.split up d) := by
  have e := split_bounds d
  rcases Nat.eq_zero_or_pos d with rfl | hp
  · simp [Double.split, Span]
  have u : (d:ℝ) < 2^128 := by exact_mod_cast h
  have l : (1:ℝ) ≤ d := by exact_mod_cast hp
  constructor <;> right <;> constructor <;>
    linarith only [u, l, e.lower.1, e.lower.2, e.upper.1, e.upper.2]

theorem triple {d : ℕ} (h : d < 2^192) :
    Span 1 193 (Double.triple down d) ∧ Span 1 193 (Double.triple up d) := by
  have e := triple_bounds d
  rcases Nat.eq_zero_or_pos d with rfl | hp
  · simp [Double.triple, Double.split, Span]
  have u : (d:ℝ) < 2^192 := by exact_mod_cast h
  have l : (1:ℝ) ≤ d := by exact_mod_cast hp
  constructor <;> right <;> constructor <;>
    linarith only [u, l, e.lower.1, e.lower.2, e.upper.1, e.upper.2]

end Span

theorem up64 {a : ℕ} {x : ℝ} (ha : Represents false a x)
    (h : Span 1 65 x) : Represents false ((alu .mul .rn).apply [a,0x43f0000000000000])
      (x * 2^64) := by
  have t : Span 0 64 ((2:ℝ)^64) := Or.inr (by norm_num)
  have b : Represents false 0x43f0000000000000 ((2:ℝ)^((64:ℕ):ℤ)) :=
    ⟨2^52,12,by decide +kernel,by norm_num⟩
  simpa only [zpow_natCast] using scale_pow ha b (by
    rw [zpow_natCast]
    exact (h.prod t).range (by decide) (by decide))

def splitWord (m : Mode) (d : ℕ) :=
  let a := (alu .mul .rn).apply [fromWord m (d / 2^64),0x43f0000000000000]
  (alu .add m).apply [a,fromWord m (d % 2^64)]

theorem split_inputs {d : ℕ} (hd : d < 2^128) :
    InRange (down (d / 2^64 : ℕ) * 2^64 + down (d % 2^64 : ℕ)) ∧
    InRange (up (d / 2^64 : ℕ) * 2^64 + up (d % 2^64 : ℕ)) := by
  have sum := ((Encloses.rounded (Nat.cast_nonneg (α := ℝ) (d / 2^64))).scale
    (by norm_num : (0:ℝ) ≤ 2^64)).add (Encloses.rounded (Nat.cast_nonneg (d % 2^64)))
  have e : ((d / 2^64 : ℕ) : ℝ) * 2^64 + ((d % 2^64 : ℕ) : ℝ) = d := by
    exact_mod_cast Nat.div_add_mod' d (2^64)
  rw [e] at sum
  have t : d ≤ 2^384 := hd.le.trans (by decide)
  rw [← div_one (d:ℝ), ← Nat.cast_one (R := ℝ)] at sum
  exact sum.inRange (by norm_num) t (by decide) (by decide)

theorem splitWord_eq {d : ℕ} (hd : d < 2^128) :
    Pair (splitWord .rm d, splitWord .rp d) (Double.split down d, Double.split up d) := by
  have hh : d / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hd
  have hl : d % 2^64 < 2^64 := Nat.mod_lt _ (by positivity)
  have h := fromWord_eq hh
  have l := fromWord_eq hl
  have ds := (Span.int hh).rnd
  have w := split_inputs hd
  exact ⟨(add (up64 h.1 ds.1) l.1 w.1).1, (add (up64 h.2 ds.2) l.2 w.2).2⟩

theorem up128 {a : ℕ} {x : ℝ} (ha : Represents false a x)
    (h : Span 1 65 x) : Represents false ((alu .mul .rn).apply [a,0x47f0000000000000])
      (x * 2^128) := by
  have t : Span 0 128 ((2:ℝ)^128) := Or.inr (by norm_num)
  have b : Represents false 0x47f0000000000000 ((2:ℝ)^((128:ℕ):ℤ)) :=
    ⟨2^52,76,by decide +kernel,by norm_num⟩
  simpa only [zpow_natCast] using scale_pow ha b (by
    rw [zpow_natCast]
    exact (h.prod t).range (by decide) (by decide))

def tripleWord (m : Mode) (d : ℕ) :=
  let a := (alu .mul .rn).apply [fromWord m (d / 2^128),0x47f0000000000000]
  (alu .add m).apply [a, splitWord m (d % 2^128)]

theorem triple_inputs {d : ℕ} (hd : d < 2^192) :
    InRange (down (d / 2^128 : ℕ) * 2^128 + Double.split down (d % 2^128)) ∧
    InRange (up (d / 2^128 : ℕ) * 2^128 + Double.split up (d % 2^128)) := by
  have sum := triple_sum d
  rw [← div_one (d:ℝ), ← Nat.cast_one (R := ℝ)] at sum
  exact sum.inRange (by norm_num) (hd.le.trans (by decide)) (by decide) (by decide)

theorem tripleWord_eq {d : ℕ} (hd : d < 2^192) :
    Pair (tripleWord .rm d, tripleWord .rp d) (Double.triple down d, Double.triple up d) := by
  have hh : d / 2^128 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hd
  have h := fromWord_eq hh
  have l := splitWord_eq (Nat.mod_lt d (by positivity : 0 < 2^128))
  have ds := (Span.int hh).rnd
  have w := triple_inputs hd
  exact ⟨(add (up128 h.1 ds.1) l.1 w.1).1, (add (up128 h.2 ds.2) l.2 w.2).2⟩

/-- Exact constant used to rescale by `2⁻ᵏ`. -/
def inverseBits (k : ℕ) := (1023-k)*2^52

private theorem inverse_eq {k : ℕ} (hk : k ≤ 64) :
    Represents false (inverseBits k) ((2:ℝ)^(-(k:ℤ))) := by
  have r : inverseBits k / 2^52 = 1023-k := Nat.mul_div_cancel _ (by positivity)
  have b := coefficient (w := inverseBits k)
    (by unfold inverseBits; omega) (by omega)
  have z : inverseBits k % 2^52 = 0 := by simp [inverseBits]
  rw [bits, z, r, Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat,
    show 1075 - (1023-k) = 52+k by omega, pow_add,
    ← div_div, div_self (by positivity : (2:ℝ)^52 ≠ 0)] at b
  rwa [zpow_neg, zpow_natCast, ← one_div]

def shr (a k : ℕ) := (alu .mul .rn).apply [a, inverseBits k]

theorem shrink {a k : ℕ} {x : ℝ} (ha : Represents false a x)
    (h : Span 1 193 x) (hk : k ≤ 64) :
    Represents false (shr a k) (x / 2^k) ∧ Span 65 193 (x / 2^k) := by
  have low : (2:ℝ)^k ≤ 2^64 := pow_le_pow_right₀ (by norm_num) hk
  have high : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have t : Span 65 193 (x/2^k) := by
    rcases h with rfl | h
    · left; simp
    right
    have hx := (show (0:ℝ) ≤ 1/2^1 by positivity).trans h.1
    exact ⟨(show (1:ℝ)/2^65 ≤ (1/2^1)/2^64 by norm_num).trans
      (div_le_div₀ hx h.1 (by positivity) low), (div_le_self hx high).trans h.2⟩
  have v : x * 2^(-(k:ℤ)) = x / 2^k := by rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  have e := scale_pow ha (inverse_eq hk) (by rw [v]; exact t.range (by decide) (by decide))
  rw [v] at e
  exact ⟨e,t⟩

theorem word_value {n : ℕ} (hn : n < 2^64) :
    Span 1 193 (down n) ∧ Span 1 193 (up n) := by
  have a : 2^65 ≤ (2:ℝ)^193 := pow_le_pow_right₀ (by norm_num) (by decide)
  have t := (Span.int hn).rnd
  exact ⟨t.1.imp_right fun e ↦ ⟨e.1, e.2.trans a⟩, t.2.imp_right fun e ↦ ⟨e.1, e.2.trans a⟩⟩

def endpoints (b : Decision.Bounds) :=
  (shr (fromWord .rm (b.lo / 2^192)) 32, shr (fromWord .rp (b.hi / 2^192 + 1)) 32)

/-- The comparison from the Q32.224 correction bounds, including the
one-unit increment before rounding the high prefix in `decide`. -/
theorem decision (x : Decision.Bounds)
    (hl : x.lo < 2^256) (hu : x.hi / 2^192 + 1 < 2^64) (p : PrefixBits) :
    test (endpoints x).1 (endpoints x).2 0 p = (Decision.data x).test 0 p := by
  have l : x.lo / 2^192 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hl
  exact endpoints_eq x
    ⟨(shrink (fromWord_eq l).1 (word_value l).1 (k := 32) (by decide)).1,
     (shrink (fromWord_eq hu).2 (word_value hu).2 (k := 32) (by decide)).1⟩ p

theorem cvt_power {k : ℕ} (hk : k < 64) : Represents false (cvt 64 (2^k)) ((2:ℝ)^k) := by
  have hn : 2^k < 2^64 := Nat.pow_lt_pow_right (by decide) hk
  have val : ((2^k : ℕ):ℝ) * 2^(0:ℤ) = (2:ℝ)^k := by simp
  obtain ⟨t,e,p⟩ := round_shift false (2^k) 0 (a:=1) (b:=(k:ℤ)) (by decide)
    (by simp) (by rw [zpow_zero,mul_one]; exact inRange_nat _ hn)
  rw [val] at p
  have ex : (Lachesis.CvtSrc.int 64 false).ex false (2^k) = .num false (2^k) 1 0 := by
    change Ex.num (decide ((((2^k) % 2^64 : ℕ) : ℤ) < 0)) ((2^k) % 2^64 : ℕ) 1 0 = _
    rw [Nat.mod_eq_of_lt hn]
    simp
  simpa [cvt, AluOp.apply, AluOp.lanes, show List.range 1 = [0] by rfl,
    ex, Lachesis.cvtFtz, e] using p

def byWidth (a k : ℕ) := (alu .div .rn).apply [a, cvt 64 (2^k)]

/-- Division by an unsigned runtime power of two. Only the exponent changes. -/
theorem byWidth_eq {a k : ℕ} {x : ℝ} (ha : Represents false a x) (h : Span 1 193 x)
    (hk : k < 64) :
    Represents false (byWidth a k) (x / 2^k) ∧ Span 65 193 (x / 2^k) := by
  have u := (shrink ha h hk.le).2
  refine ⟨?_,u⟩
  have ran := u.range (by decide) (by decide)
  obtain ⟨s,e,he,rfl⟩ := ha
  obtain ⟨t,f,hf,ht⟩ := cvt_power hk
  have hp : t ≠ 0 := by
    intro eq
    rw [eq,Nat.cast_zero,zero_mul] at ht
    exact (by positivity : (2:ℝ)^k ≠ 0) ht
  have val : (s:ℝ)/t * 2^(e-f) = (s:ℝ)*2^e / 2^k := by
    rw [ht,zpow_sub₀ (by norm_num)]
    ring
  have fit : (s:ℝ)/t * 2^(e-f) = (s:ℝ)*2^(e-(k:ℤ)) := by
    rw [val,zpow_sub₀ (by norm_num),zpow_natCast,mul_div_assoc]
  obtain ⟨w,r,q⟩ := round_ratio false s t (e-f) (Nat.pos_of_ne_zero hp)
    (significand_lt he) fit (by rwa [val])
  have div : Arith.div.eval .rn ([a,cvt 64 (2^k)].map (f64.ex false)) =
      .num false s t (e-f) := by
    simp [he,hf,Arith.eval, Ex.div, hp]
  rw [← div] at r
  rw [val] at q
  rw [byWidth,(evaluated r).1]
  exact q

def based (l u k : ℕ) := squareWords (byWidth l k, byWidth u k)

theorem based_eq {k a b : ℕ} {x y : ℝ} (hk : k < 64)
    (r : Pair (a,b) (x,y)) (s : Span 1 193 x ∧ Span 1 193 y) :
    let l := x / 2^k
    let u := y / 2^k
    Pair (based a b k) (down (l*l), up (u*u)) ∧
      Span 131 387 (down (l*l)) ∧ Span 131 387 (up (u*u)) := by
  obtain ⟨p,t⟩ := byWidth_eq r.1 s.1 hk
  obtain ⟨q,v⟩ := byWidth_eq r.2 s.2 hk
  have h1 := t.prod t
  have h2 := v.prod v
  exact ⟨⟨(mul p p (h1.range (by decide) (by decide))).1,
    (mul q q (h2.range (by decide) (by decide))).2⟩, h1.rnd.1, h2.rnd.2⟩

def white (d k : ℕ) := based (fromWord .rm d) (fromWord .rp d) k

theorem white_eq {k d : ℕ} (hk : k < 64) (hd : d < 2^64) :
    let x := (Argument.white d (2^k)).data
    Pair (white d k) (x.lo, x.hi) := by
  simp only [Argument.data, bounds, Nat.cast_pow, Nat.cast_ofNat]
  exact (based_eq hk (fromWord_eq hd) (word_value hd)).1

def denominator (a b : ℕ) :=
  let l := (alu .mul .rm).apply [splitWord .rm a,splitWord .rm b]
  let u := (alu .mul .rp).apply [splitWord .rp a,splitWord .rp b]
  ((alu .div .rm).apply [0x3ff0000000000000,u],
   (alu .div .rp).apply [0x3ff0000000000000,l])

theorem denominator_eq {a b : ℕ} (ha : 0 < a ∧ a < 2^128) (hb : 0 < b ∧ b < 2^128) :
    let l := down (Double.split down a * Double.split down b)
    let u := up (Double.split up a * Double.split up b)
    Pair (denominator a b) (down (1/u),up (1/l)) ∧
      Span 260 4 (down (1/u)) ∧ Span 260 4 (up (1/l)) := by
  have al := splitWord_eq ha.2
  have bl := splitWord_eq hb.2
  have l := (Span.split ha.2).1.prod (Span.split hb.2).1
  have u := (Span.split ha.2).2.prod (Span.split hb.2).2
  have ml := (mul al.1 bl.1 (l.range (by decide) (by decide))).1
  have mu := (mul al.2 bl.2 (u.range (by decide) (by decide))).2
  have e := (split_bounds a).mul (split_bounds b) (k := 8) (by norm_num)
    (by norm_num) (by norm_num)
  have p : (0:ℝ) < a*b := mul_pos (Nat.cast_pos.mpr ha.1) (Nat.cast_pos.mpr hb.1)
  have pd := (mul_pos p (by norm_num : (0:ℝ) < 1 - 8 / 2^52)).trans_le e.lower.1
  have pu := p.trans_le e.upper.1
  have il := u.rnd.2.inv pu
  have iu := l.rnd.1.inv pd
  exact ⟨⟨(reciprocal mu pu (il.range (by decide) (by decide))).1,
    (reciprocal ml pd (iu.range (by decide) (by decide))).2⟩, il.rnd.1, iu.rnd.2⟩

def gadget (d a b k : ℕ) :=
  let r := based (tripleWord .rm d) (tripleWord .rp d) k
  let g := denominator a b
  ((alu .mul .rm).apply [r.1,g.1], (alu .mul .rp).apply [r.2,g.2])

theorem gadget_eq {d a b k : ℕ} (hd : d < 2^192)
    (ha : 0 < a ∧ a < 2^128) (hb : 0 < b ∧ b < 2^128) (hk : k < 64) :
    let x := (Argument.gadget d a b (2^k)).data
    Pair (gadget d a b k) (x.lo, x.hi) := by
  obtain ⟨m,l,u⟩ := based_eq hk (tripleWord_eq hd) (Span.triple hd)
  obtain ⟨e,p,q⟩ := denominator_eq ha hb
  simp only [Argument.data, bounds, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨(mul m.1 e.1 ((l.prod p).range (by decide) (by decide))).1,
    (mul m.2 e.2 ((u.prod q).range (by decide) (by decide))).2⟩

open Geometric SigabaNeo.Lattices.Trapdoor.MP12

/-- The actual format of a nonempty candidate from the scalar kernels. -/
def Fits : Argument → Prop
  | .white d w => d < 2^64 ∧ ∃ k ≤ 59, w = 2^k
  | .gadget d a b w =>
    d < 2^192 ∧ (0 < a ∧ a < 2^128) ∧ (0 < b ∧ b < 2^128) ∧ ∃ k ≤ 35, w = 2^k

def inputsOf : Argument → ℕ × ℕ
  | .white d w => white d w.log2
  | .gadget d a b w => gadget d a b w.log2

theorem inputsOf_eq {x : Argument} (h : Fits x) :
    Pair (inputsOf x) (x.data.lo, x.data.hi) := by
  cases x with
  | white d w =>
    obtain ⟨hd,k,hk,rfl⟩ := h
    rw [inputsOf, Nat.log2_eq_log_two, Nat.log_pow (by decide)]
    exact white_eq (by omega) hd
  | gadget d a b w =>
    obtain ⟨hd,ha,hb,k,hk,rfl⟩ := h
    rw [inputsOf, Nat.log2_eq_log_two, Nat.log_pow (by decide)]
    exact gadget_eq hd ha hb (by omega)

variable {s c : ℝ} {h : ℕ}

def Supported (f : Source s c h) := ∀ z, offset ⌊c⌋ z / h < 16 → Fits (f.arg z)

/-- Execute the scalar comparison on the actual proposal words. The
second output tells the caller whether to consume the extra three words. -/
noncomputable def read (f : Source s c h) [NeZero h] (w : ProposalWords) :
    Option ℤ × Bool :=
  let x := decode h w
  match bucket x.1 with
  | none => (none, false)
  | some b =>
    let z := candidate ⌊c⌋ h b x.2.1 x.2.2.1
    let a := f.arg z
    let t := inputsOf a
    let quick := test t.1 t.2 b.val (highBits x.2.2.2)
    let accept := quick.getD (decide (x.2.2.2.val < resolve a b.val))
    (if accept then some z else none, quick.isNone)

theorem read_eq {f : Source s c h} [NeZero h] (hf : Supported f) (w : ProposalWords) :
    read f w = wordStep f w := by
  unfold read wordStep flagged
  generalize decode h w = x
  simp only [pack, Equiv.coe_fn_symm_mk]
  cases e : bucket x.1 with
  | none => rfl
  | some b =>
    let z := candidate ⌊c⌋ h b x.2.1 x.2.2.1
    have hb : offset ⌊c⌋ z / h = b.val := candidate_bucket c (h := h)
      (x.1,x.2.1,x.2.2.1) b
    have t := inputsOf_eq (hf z (hb.trans_lt b.isLt))
    have a := source_eq f z t b.isLt.le (highBits x.2.2.2)
    exact congrArg (fun q : Option Bool ↦
      (if q.getD (decide (x.2.2.2.val < resolve (f.arg z) b.val)) then some z else none,
        q.isNone)) a

open Cslib Cslib.Probability

/-- Joint trial law of the signed result and tie flag, including rejection. -/
theorem read_law {f : Source s c h} [NeZero h] (hf : Supported f) :
    (PMF.uniformOfFintype ProposalWords).map (read f) = marked f := by
  rw [show read f = wordStep f from funext (read_eq hf)]
  exact wordLaw_eq f

def quick (bd : Decision.Bounds) (p : PrefixBits) :=
  let x := endpoints bd
  test x.1 x.2 0 p

/-- Application of the PTX test to a reached perturbation round. -/
theorem interval_eq {m n : ℕ} {X : Integral m n} {scale : ℕ} {p : ZV m}
    (hr : rowBound X ≤ 2^35) (hs : scale ≤ 30) (hn : n ≤ 2^16)
    (hd : Decision.firstTerm (scaledImage (realM X) scale (realV p)) ≤ 64)
    {k : ℕ} (hk : k ≤ 224) (c : ComparisonCoin) :
    let bd := Decision.interval X scale p k
    quick bd (highBits c) =
      (Decision.data bd).test 0 (highBits c) := by
  obtain ⟨a,_,b⟩ := Decision.interval_fits hr hs hn hd hk
  exact decision _ a b _

end SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
