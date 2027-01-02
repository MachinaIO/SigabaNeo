import Model.Syntax
import SigabaNeoStd.Lattices.GPU.Trapdoor.Rounding

/-!
# PTX arithmetic in the comparison filter

Use the binary64 ALU of Lachesis on register words for the directed
multiplications, sign changes and fused multiply-adds in `compare`.
The final comparisons use the same upper-first ordering as the kernel.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX

open Lachesis.Float
open Lachesis (AluOp)

def alu (o : Arith) (m : Mode) := AluOp.flt o f64 1 m false false

theorem evaluated {o : Arith} {m : Mode} {xs : List ℕ} {w : ℕ}
    (he : f64.round m false false (o.eval m (xs.map (f64.ex false))) = some w) :
    (alu o m).apply xs = w ∧ (alu o m).unspec xs = none := by
  simp [alu, AluOp.apply, AluOp.unspec, AluOp.lanes, show List.range 1 = [0] by rfl, he]

theorem directed {o : Arith} {xs : List ℕ} {n : ℕ} {q : ℤ} {x : ℝ}
    (he : ∀ m, o.eval m (xs.map (f64.ex false)) = .num false n 1 q)
    (hx : x = (n:ℝ) * 2^q) (h : InRange x) :
    Represents false ((alu o .rm).apply xs) (down x) ∧
    Represents false ((alu o .rp).apply xs) (up x) := by
  have a : (n:ℝ) / (1:ℕ) * 2^q = x := by rw [hx, Nat.cast_one, div_one]
  have b := directed_round n 1 q (by decide) (by rwa [a])
  rw [a] at b
  obtain ⟨⟨l, hl, el⟩, ⟨u, hu, eu⟩⟩ := b
  rw [← he .rm] at hl
  rw [← he .rp] at hu
  rw [(evaluated hl).1, (evaluated hu).1]
  exact ⟨el, eu⟩

theorem mul {a b : ℕ} {x y : ℝ} (ha : Represents false a x) (hb : Represents false b y)
    (h : InRange (x*y)) :
    Represents false ((alu .mul .rm).apply [a,b]) (down (x*y)) ∧
    Represents false ((alu .mul .rp).apply [a,b]) (up (x*y)) := by
  obtain ⟨s, e, he, rfl⟩ := ha
  obtain ⟨t, f, hf, rfl⟩ := hb
  apply directed (n := s*t) (q := e+f) _ _ h
  · intro m
    simp [he, hf, Arith.eval, Ex.mul]
  · rw [Nat.cast_mul, zpow_add₀ (by norm_num)]
    ring

theorem negate {a : ℕ} {x : ℝ} (ha : Represents false a x) (h : InRange x) :
    Represents true ((alu .neg .rn).apply [a]) x := by
  obtain ⟨s, e, he, rfl⟩ := ha
  obtain ⟨w, hw, h'⟩ := round_exact true s e (significand_lt he) h
  have ha : f64.round .rn false false (Arith.neg.eval .rn ([a].map (f64.ex false))) =
      some w := by
    rw [List.map_cons, he, List.map_nil]
    exact hw
  rw [(evaluated ha).1]
  exact h'

theorem over (neg : Bool) (n : ℕ) {q e : ℤ} (h : e ≤ q) :
    (Ex.over neg n 1 (q - e) : ℝ) * 2^e = (if neg then -1 else 1) * n * (2:ℝ)^q := by
  rw [Ex.over, Int.cast_mul, Int.cast_ite, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ (by norm_num)]
  push_cast
  field_simp

theorem one : f64.ex false 0x3ff0000000000000 = .num false (2^52) 1 (-52) := by
  decide +kernel

theorem fused {a b : ℕ} {x y : ℝ} (ha : Represents true a x) (hb : Represents false b y)
    (h : 1/2^512 ≤ 1 - x*y ∧ 1 - x*y ≤ 2^512) :
    Represents false ((alu .fma .rm).apply [a,b,0x3ff0000000000000]) (down (1-x*y)) ∧
    Represents false ((alu .fma .rp).apply [a,b,0x3ff0000000000000]) (up (1-x*y)) := by
  obtain ⟨s, e, he, h1⟩ := ha
  obtain ⟨t, f, hf, h2⟩ := hb
  let g := min (e+f) (-52)
  let v := Ex.over true (s*t) 1 (e+f-g) + Ex.over false (2^52) 1 (-52-g)
  have val : (v:ℝ) * 2^g = 1 - x*y := by
    unfold v
    rw [Int.cast_add, add_mul, over true _ (min_le_left _ _), over false _ (min_le_right _ _),
      h1, h2, zpow_add₀ (by norm_num) e f]
    norm_num
    ring
  have vp : 0 < v := by
    have t : 0 < (v:ℝ) * 2^g := val.symm ▸ ((by positivity : (0:ℝ) < 1/2^512).trans_le h.1)
    exact_mod_cast pos_of_mul_pos_left t (by positivity)
  refine directed (n := v.natAbs) (q := g) ?_ ?_ (Or.inr h)
  · intro m
    simp only [List.map_cons, List.map_nil, he, hf, one, Arith.eval, Ex.mul, Ex.add]
    change Ex.num (if v = 0 then _ else decide (v < 0)) v.natAbs 1 g = _
    rw [ite_eq_right vp.ne', decide_eq_false (not_lt.mpr vp.le)]
  · rw [Nat.cast_natAbs, abs_of_pos vp]
    exact val.symm

def hornerWords (lo hi k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  let a := (alu .mul .rp).apply [hi, coeffUp k]
  let b := (alu .mul .rm).apply [lo, coeffDown k]
  ((alu .fma .rm).apply [(alu .neg .rn).apply [a],s.2,0x3ff0000000000000],
   (alu .fma .rp).apply [(alu .neg .rn).apply [b],s.1,0x3ff0000000000000])

def startWords (lo hi : ℕ) : ℕ × ℕ :=
  let f := hornerWords lo hi
  f 1 (f 2 (f 3 (f 4 (f 5 (0, 0x3ff0000000000000)))))

def squareWords (s : ℕ × ℕ) : ℕ × ℕ :=
  ((alu .mul .rm).apply [s.1,s.1], (alu .mul .rp).apply [s.2,s.2])

def expWords (lo hi : ℕ) : ℕ × ℕ := squareWords^[14] (startWords lo hi)

def Pair (w : ℕ × ℕ) (s : ℝ × ℝ) :=
  Represents false w.1 s.1 ∧ Represents false w.2 s.2

variable {lo hi : ℝ} {l u : ℕ} (inputs : Pair (l,u) (lo,hi))
  (hl : Separated lo) (hh : Separated hi) (hle : lo ≤ 64) (hu : hi ≤ 64)

include inputs hl hh hle hu in
theorem hornerWords_eq {k : ℕ} (h : 1 ≤ k) (h' : k ≤ 5)
    {w : ℕ × ℕ} {s : ℝ × ℝ} (hs : Pair w s ∧ Band 0 (11/10) s) :
    Pair (hornerWords l u k w) (step lo hi k s) ∧ Band 0 (11/10) (step lo hi k s) := by
  have a : Represents false (coeffUp k) (bits (coeffUp k)) := by
    apply coefficient <;> interval_cases k <;> decide
  have b : Represents false (coeffDown k) (bits (coeffDown k)) := by
    apply coefficient <;> interval_cases k <;> decide
  obtain ⟨bd, bu, dn, ur⟩ := products_inRange hl hh hle hu h h'
  have na := negate (mul inputs.2 a bu).2 ur
  have nb := negate (mul inputs.1 b bd).1 dn
  have t := step_inRange hl hh hle hu h h' hs.2.1 hs.2.2
  have r := horner hl hh hle hu h h' hs.2
  refine ⟨⟨(fused na hs.1.2 t.1).1, (fused nb hs.1.1 t.2.1).2⟩, ?_⟩
  unfold Band at r ⊢
  constructor <;> constructor <;> linarith only [r.1.1, r.1.2, r.2.1, r.2.2]

include inputs hl hh hle hu in
theorem expWords_eq : Pair (expWords l u) (expBounds lo hi) := by
  have z : Pair (0,0x3ff0000000000000) (0,1) ∧ Band 0 (11/10) (0,1) :=
    ⟨⟨⟨0,-1074, by decide +kernel, by simp⟩, ⟨2^52,-52, one, by norm_num⟩⟩,
      by norm_num [Band]⟩
  have a := hornerWords_eq inputs hl hh hle hu (k := 5) (by decide) (by decide) z
  have b := hornerWords_eq inputs hl hh hle hu (k := 4) (by decide) (by decide) a
  have c := hornerWords_eq inputs hl hh hle hu (k := 3) (by decide) (by decide) b
  have d := hornerWords_eq inputs hl hh hle hu (k := 2) (by decide) (by decide) c
  have e := hornerWords_eq inputs hl hh hle hu (k := 1) (by decide) (by decide) d
  suffices hs : ∀ n ≤ 14, Pair (squareWords^[n] (startWords l u))
      (square^[n] (taylor lo hi)) from hs 14 le_rfl
  intro n hn
  induction n with
  | zero => exact e.1
  | succ n ih =>
    have p := ih (by omega)
    have q := square_inputs hl hh hle hu hn
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(mul p.1 p.1 q.1).1, (mul p.2 p.2 q.2).2⟩

def cvt (w n : ℕ) := (AluOp.fcvt (.int w false) f64 1 1 .rn false false false).apply [n]

theorem cvt_eq {w n : ℕ} (hn : n < 2^w) (ht : n < 2^53) :
    Represents false (cvt w n) n := by
  have h : InRange (n * (2:ℝ)^(0:ℤ)) := by
    rw [zpow_zero, mul_one]
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · left; simp
    right
    have l : (1:ℝ) ≤ n := by exact_mod_cast hp
    have u : (n:ℝ) < 2^53 := by exact_mod_cast ht
    exact ⟨le_trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))) l,
      u.le.trans (pow_le_pow_right₀ (by norm_num) (by decide))⟩
  obtain ⟨t, e, p⟩ := round_exact false n 0 ht h
  rw [zpow_zero, mul_one] at p
  have v : cvt w n = t := by
    have ex : (Lachesis.CvtSrc.int w false).ex false n = .num false n 1 0 := by
      change Ex.num (decide (((n % 2^w : ℕ) : ℤ) < 0)) (n % 2^w : ℕ) 1 0 = _
      simp [Nat.mod_eq_of_lt hn]
    simp [cvt, AluOp.apply, AluOp.lanes, show List.range 1 = [0] by rfl,
      ex, Lachesis.cvtFtz, e]
  rwa [v]

theorem scale_pow {a b : ℕ} {x : ℝ} {k : ℤ} (ha : Represents false a x)
    (hb : Represents false b (2^k)) (h : InRange (x * 2^k)) :
    Represents false ((alu .mul .rn).apply [a,b]) (x * 2^k) := by
  obtain ⟨s,e,he,rfl⟩ := ha
  obtain ⟨t,f,hf,ht⟩ := hb
  have ve : (s:ℝ) * 2^e * 2^k = (s:ℝ) * 2^(e+k) := by
    rw [zpow_add₀ (by norm_num), ← mul_assoc]
  rw [ve] at h ⊢
  have u : ((s*t:ℕ):ℝ) * 2^(e+f) = (s:ℝ) * 2^(e+k) := by
    rw [← ve, ht, Nat.cast_mul, zpow_add₀ (by norm_num) e f]
    ring
  obtain ⟨v,hv,vr⟩ := round_shift false (s*t) (e+f) (significand_lt he) u (by rwa [u])
  rw [u] at vr
  have r : f64.round .rn false false (Arith.mul.eval .rn
      ([a,b].map (f64.ex false))) = some v := by
    simp only [List.map_cons, List.map_nil, he, hf, Arith.eval, Ex.mul]
    exact hv
  rw [(evaluated r).1]
  exact vr

theorem scale {a : ℕ} {x : ℝ} (ha : Represents false a x) {k : ℕ} (hk : k ≤ 41)
    (h : InRange (x * 2^k)) :
    Represents false ((alu .mul .rn).apply [a, cvt 64 (2^k)]) (x * 2^k) := by
  have hp : 2^k < 2^53 := Nat.pow_lt_pow_right (by decide) (by omega)
  have t := cvt_eq (w := 64) (hp.trans (by decide)) hp
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] at t
  simpa only [zpow_natCast] using scale_pow ha t (by simpa only [zpow_natCast])

theorem signedPredicate {u v : Bool} {a b : ℕ} {x y : ℝ} (ha : Represents u a x)
    (hb : Represents v b y) (p : Rel) :
    (AluOp.fsetp p f64 false 1).apply [a,b] =
      if p.holds (some (compare (if u then -x else x) (if v then -y else y))) then 1 else 0 := by
  obtain ⟨s, e, he, hs⟩ := ha
  obtain ⟨t, f, hf, ht⟩ := hb
  let g := min e f
  let l := Ex.over u s 1 (e-g)
  let r := Ex.over v t 1 (f-g)
  have a1 : (l:ℝ)*2^g = (if u then -x else x) := by
    rw [hs]
    rw [over u s (min_le_left e f)]
    cases u <;> simp
  have a2 : (r:ℝ)*2^g = (if v then -y else y) := by
    rw [ht]
    rw [over v t (min_le_right e f)]
    cases v <;> simp
  have po : (0:ℝ) < 2^g := by positivity
  have cmp : compare l r = compare (if u then -x else x) (if v then -y else y) := by
    rw [← a1, ← a2]
    rcases lt_trichotomy l r with h | h | h
    · rw [Int.compare_eq_lt.mpr h, compare_lt_iff_lt.mpr
        (mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) po)]
    · simp [h]
    · rw [Int.compare_eq_gt.mpr h, compare_gt_iff_gt.mpr
        (mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) po)]
  rw [AluOp.apply, he, hf, Ex.cmp]
  change (if p.holds (some (compare l r)) then 1 else 0) = _
  rw [cmp]

private theorem predicate {a b : ℕ} {x y : ℝ} (ha : Represents false a x)
    (hb : Represents false b y) (p : Rel) :
    (AluOp.fsetp p f64 false 1).apply [a,b] =
      if p.holds (some (compare x y)) then 1 else 0 := by
  exact signedPredicate ha hb p

def le (a b : ℕ) := (AluOp.fsetp ⟨true,true,false,false⟩ f64 false 1).apply [a,b]

def gt (a b : ℕ) := (AluOp.fsetp ⟨false,false,true,false⟩ f64 false 1).apply [a,b]

theorem predicates {a b : ℕ} {x y : ℝ} (ha : Represents false a x)
    (hb : Represents false b y) : (le a b = 1 ↔ x ≤ y) ∧ (gt a b = 1 ↔ y < x) := by
  rw [le, gt, predicate ha hb, predicate ha hb]
  rcases lt_trichotomy x y with h | h | h
  · simp [compare_lt_iff_lt.mpr h, Rel.holds, h.le, not_lt.mpr h.le]
  · simp [h, Rel.holds]
  · simp [compare_gt_iff_gt.mpr h, Rel.holds, h, not_le.mpr h]

def ge64 (a : ℕ) :=
  (AluOp.fsetp ⟨false,true,true,false⟩ f64 false 1).apply [a,0x4050000000000000]

def lt64 (a : ℕ) :=
  (AluOp.fsetp ⟨true,false,false,true⟩ f64 false 1).apply [a,0x4050000000000000]

theorem guards {a : ℕ} {x : ℝ} (ha : Represents false a x) :
    (ge64 a = 1 ↔ 64 ≤ x) ∧ (lt64 a = 0 ↔ 64 ≤ x) := by
  have c : Represents false 0x4050000000000000 64 :=
    ⟨2^52,-46,by decide +kernel,by norm_num⟩
  rw [ge64, lt64, predicate ha c, predicate ha c]
  rcases lt_trichotomy x 64 with h | h | h
  · simp [compare_lt_iff_lt.mpr h, Rel.holds, not_le.mpr h]
  · simp [h, Rel.holds]
  · simp [compare_gt_iff_gt.mpr h, Rel.holds, h.le]

def factor (b : ℕ) :=
  (AluOp.shl 64).apply [1, (AluOp.add 32).apply [b,26]]

theorem factor_eq {b : ℕ} (h : b ≤ 16) : factor b = 2^(26+b) := by
  interval_cases b <;> decide +kernel

/-- Return no, yes, or request the exact comparison. -/
def test (l u b : ℕ) (p : PrefixBits) : Option Bool :=
  if b = 16 ∨ ge64 l = 1 then some false
  else if lt64 u = 0 then if p.val = 0 then none else some false
  else
    let s := expWords l u
    let t := cvt 64 (factor b)
    if le ((alu .mul .rn).apply [s.2,t]) (cvt 32 p.val) = 1 then some false
    else if gt ((alu .mul .rn).apply [s.1,t]) (cvt 32 ((AluOp.add 32).apply [p.val,1])) = 1 then some true
    else none

include inputs hl hh in
theorem test_eq {b : ℕ} (hb : b ≤ 16) (p : PrefixBits) :
    test l u b p = (bounds lo hi).test b p := by
  have pc : (AluOp.add 32).apply [p.val,1] = p.val+1 := by
    rw [AluOp.apply, Nat.mod_eq_of_lt (by have := p.isLt; omega)]
  unfold test bounds FilterData.test
  simp only [(guards inputs.1).1, (guards inputs.2).2, factor_eq hb, pc]
  by_cases e : b = 16 ∨ 64 ≤ lo
  · simp only [ite_eq_left e]
  simp only [ite_eq_right e]
  by_cases h : 64 ≤ hi
  · simp only [ite_eq_left h]
  simp only [ite_eq_right h]
  have hu := (lt_of_not_ge h).le
  have hle : lo ≤ 64 := le_of_not_gt (fun g => e (.inr g.le))
  have a := expWords_eq inputs hl hh hle hu
  have t := compare_range hl hh hle hu (show b < 16 by omega)
  have k : 26+b ≤ 41 := by omega
  have s := scale a.1 k t.1
  have r := scale a.2 k t.2
  have hp := p.isLt
  have cp := cvt_eq (w := 32) (n := p.val) (by omega) (by omega)
  have cq := cvt_eq (w := 32) (n := p.val+1) (by omega) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at cq
  simp only [(predicates r cp).1, (predicates s cq).2]

theorem source_eq {s c : ℝ} {h : ℕ} (f : Geometric.Source s c h) (z : ℤ)
    (a : Pair (l,u) ((f.data z).lo, (f.data z).hi))
    {b : ℕ} (hb : b ≤ 16) (p : PrefixBits) :
    test l u b p = (f.data z).test b p := by
  have t := source_separated f z
  rw [test_eq a t.1 t.2 hb]
  unfold Geometric.Source.data
  cases f.arg z <;> rfl

theorem endpoints_eq (x : Decision.Bounds)
    (a : Pair (l,u) ((Decision.data x).lo, (Decision.data x).hi)) (p : PrefixBits) :
    test l u 0 p = (Decision.data x).test 0 p := by
  have t := endpoints_separated x
  exact test_eq a t.1 t.2 (by decide) p

end SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
