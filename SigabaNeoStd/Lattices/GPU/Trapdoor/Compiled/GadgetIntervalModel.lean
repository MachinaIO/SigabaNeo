import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReciprocalModel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Normal

/-!
# Register words of the filter endpoints in gadget_kernel

The three kinds of draws share this block. It converts the two-word
distance, scales by the inverse of the profile width and rounds the
squares and products outward. The endpoint words feed the same test
as the corresponding scalar source.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval
open Lachesis Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal (scale64 Split split)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

variable {d a b k lo hi g : ℕ}

/-! ## The register words -/

/-- The high distance word, converted in mode `m` and scaled by `2^64`. -/
def top (m : Mode) (d : ℕ) : ℕ := (PTX.alu .mul .rn).apply [fromWord m (d / 2^64),scale64]

/-- The distance, converted in mode `m` as a two-word integer. -/
def whole (m : Mode) (d : ℕ) : ℕ := (PTX.alu .add m).apply [top m d,fromWord m (d % 2^64)]

/-- The converted distance, divided by the width `2^g`. -/
def scaled (m : Mode) (d g : ℕ) : ℕ := (PTX.alu .mul .rn).apply [whole m d,inverseBits g]

/-- The lower and the upper square of the scaled distance. -/
def squares (d g : ℕ) : ℕ × ℕ :=
  ((PTX.alu .mul .rm).apply [scaled .rm d g,scaled .rm d g],
   (PTX.alu .mul .rp).apply [scaled .rp d g,scaled .rp d g])

/-- The two endpoint words of the filter. -/
def ends (d a b g : ℕ) : ℕ × ℕ :=
  ((PTX.alu .mul .rm).apply [(squares d g).1,(Reciprocal.pair a b).1],
   (PTX.alu .mul .rp).apply [(squares d g).2,(Reciprocal.pair a b).2])

theorem whole_eq (m : Mode) (d : ℕ) : whole m d = splitWord m d := rfl

theorem scaled_eq (m : Mode) (d g : ℕ) : scaled m d g = Double.PTX.shr (splitWord m d) g := rfl

theorem squares_eq (d g : ℕ) : squares d g = based (splitWord .rm d) (splitWord .rp d) g := by
  rw [squares,scaled_eq,scaled_eq]
  rfl

theorem squares_fst (d g : ℕ) :
    (PTX.alu .mul .rm).apply [scaled .rm d g,scaled .rm d g] = (squares d g).1 := rfl

theorem squares_snd (d g : ℕ) :
    (PTX.alu .mul .rp).apply [scaled .rp d g,scaled .rp d g] = (squares d g).2 := rfl

theorem ends_fst (d a b g : ℕ) :
    (PTX.alu .mul .rm).apply [(squares d g).1,(Reciprocal.pair a b).1] = (ends d a b g).1 := rfl

theorem ends_snd (d a b g : ℕ) :
    (PTX.alu .mul .rp).apply [(squares d g).2,(Reciprocal.pair a b).2] = (ends d a b g).2 := rfl

theorem top_lt (m : Mode) (d : ℕ) : top m d < 2^64 := alu_lt _ _ _

theorem whole_lt (m : Mode) (d : ℕ) : whole m d < 2^64 := alu_lt _ _ _

theorem scaled_lt (m : Mode) (d g : ℕ) : scaled m d g < 2^64 := alu_lt _ _ _

theorem squares_lt (d g : ℕ) : (squares d g).1 < 2^64 ∧ (squares d g).2 < 2^64 :=
  ⟨alu_lt _ _ _,alu_lt _ _ _⟩

theorem ends_lt (d a b g : ℕ) : (ends d a b g).1 < 2^64 ∧ (ends d a b g).2 < 2^64 :=
  ⟨alu_lt _ _ _,alu_lt _ _ _⟩

/-! ## The two distance words -/

/-- The low word of a distance given by its two words. -/
theorem join_low (hl : lo < 2^64) : (hi*2^64 + lo) % 2^64 = lo := by omega

/-- The high word of a distance given by its two words. -/
theorem join_high (hl : lo < 2^64) : (hi*2^64 + lo) / 2^64 = hi := by omega

/-- Two register words form a distance below `2^128`. -/
theorem join_lt (hl : lo < 2^64) (hh : hi < 2^64) : hi*2^64 + lo < 2^128 := by omega

/-! ## The model -/

/-- The argument of the gadget sampler at distance `d`, factors `a` and `b` and width `2^g`. -/
def arg (d a b g : ℕ) : Argument := .gadget d a b (2^g)

/-- The endpoint words are the endpoint words of the model at width `2^g`. -/
theorem ends_gadget (ha : a < 2^64) (hb : b < 2^64) : ends d a b g = PTX.gadget d a b g := by
  rw [ends,squares_eq]
  exact Reciprocal.gadget_eq ha hb

/-- The endpoint words are the inputs that the scalar sampler passes to `Double.PTX.test`. -/
theorem ends_eq (ha : a < 2^64) (hb : b < 2^64) : ends d a b g = inputsOf (arg d a b g) := by
  rw [ends_gadget ha hb,arg,inputsOf,Nat.log2_eq_log_two,Nat.log_pow (by decide)]

/-- The argument has the format of a scalar gadget candidate. -/
theorem fits (hg : g ≤ 34) (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) :
    Fits (arg d a b g) := ⟨hd,ha,hb,g,hg,rfl⟩

theorem valid (ha : 0 < a) (hb : 0 < b) : (arg d a b g).valid := ⟨ha,hb⟩

/-- The endpoint words read the two endpoints of the gadget argument exactly. -/
theorem ends_pair (hg : g ≤ 34) (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) :
    Pair (ends d a b g) ((arg d a b g).data.lo,(arg d a b g).data.hi) := by
  rw [ends_eq ha.2 hb.2]
  exact inputsOf_eq (fits hg hd ha hb)

theorem denominator_le (hg : g ≤ 34) (ha : a < 2^63) (hb : b < 2^63) :
    a*b*(2^g*2^g) ≤ 2^194 := by
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  have bound := Nat.mul_le_mul (Nat.mul_le_mul ha.le hb.le) (Nat.mul_le_mul hw hw)
  exact bound

/-- The endpoints of the gadget argument are zero or at least `2^-195`, and ordered. -/
theorem separated (hg : g ≤ 34) (d : ℕ) (ha : 0 < a ∧ a < 2^63) (hb : 0 < b ∧ b < 2^63) :
    Separated (arg d a b g).data.lo ∧ Separated (arg d a b g).data.hi ∧
      (arg d a b g).data.lo ≤ (arg d a b g).data.hi := by
  have e := (arg d a b g).enclosure (valid ha.1 hb.1)
  have l := e.lower.1
  have u := e.upper.1
  have top := denominator_le hg ha.2 hb.2
  have pos : 0 < (arg d a b g).denominator :=
    Nat.mul_pos (Nat.mul_pos ha.1 hb.1) (by positivity)
  refine ⟨?_,?_,e.lower.2.trans e.upper.1⟩
  all_goals
    by_cases z : (arg d a b g).numerator = 0
    · have eq : (arg d a b g).value = 0 := by rw [Argument.value_eq,z]; simp
      first
        | exact Or.inl (by linarith only [e.nonneg,eq,e.lower.2])
        | exact Or.inl (by linarith only [eq,u,e.upper.2])
    · have hd : (0:ℝ) < (arg d a b g).denominator := by exact_mod_cast pos
      have hnum : (1:ℝ) ≤ (arg d a b g).numerator := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
      have hden : ((arg d a b g).denominator:ℝ) ≤ 2^194 := by exact_mod_cast top
      have v : 1 / 2^194 ≤ (arg d a b g).value := by
        rw [Argument.value_eq]
        exact div_le_div₀ (Nat.cast_nonneg _) hnum hd hden
      first
        | exact Or.inr (by linarith only [v,l])
        | exact Or.inr (by linarith only [v,u])

/-- The filter on the endpoint words is the filter of the gadget argument, at every
bucket. -/
theorem test_gadget (hg : g ≤ 34) (hd : d < 2^128) (ha : 0 < a ∧ a < 2^63) (hb : 0 < b ∧ b < 2^63)
    (hk : k ≤ 16) (p : PrefixBits) :
    test (ends d a b g).1 (ends d a b g).2 k p = (arg d a b g).data.test k p := by
  obtain ⟨sl,sh,hle⟩ := separated hg d ha hb
  have e := PTX.test_eq (ends_pair hg hd ⟨ha.1,ha.2.trans (by decide)⟩ ⟨hb.1,hb.2.trans (by decide)⟩) sl sh hle hk p
  rwa [show bounds (arg d a b g).data.lo (arg d a b g).data.hi = (arg d a b g).data from rfl] at e

/-! ## Exact results -/

/-- Every binary64 result of the block is specified and exact. -/
structure Words (d a b g : ℕ) : Prop where
  high : Split (d / 2^64)
  low : Split (d % 2^64)
  topDown : Exact (top .rm d)
  topUp : Exact (top .rp d)
  wholeDown : Exact (whole .rm d)
  wholeUp : Exact (whole .rp d)
  scaledDown : Exact (scaled .rm d g)
  scaledUp : Exact (scaled .rp d g)
  squareDown : Exact (squares d g).1
  squareUp : Exact (squares d g).2
  lower : Exact (ends d a b g).1
  upper : Exact (ends d a b g).2

theorem words (hg : g ≤ 34) (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) :
    Words d a b g := by
  have hh : d / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hd
  have hl : d % 2^64 < 2^64 := Nat.mod_lt _ (by positivity)
  have f := fromWord_eq hh
  have ds := (Span.int hh).rnd
  have t : Span 0 64 ((2:ℝ)^64) := Or.inr (by norm_num)
  have c : Represents false scale64 ((2:ℝ)^((64:ℕ):ℤ)) :=
    ⟨2^52,12,by decide +kernel,by norm_num⟩
  have w := splitWord_eq hd
  have s := Span.split hd
  obtain ⟨p,i⟩ := shrink w.1 s.1 (k := g) (by omega)
  obtain ⟨q,j⟩ := shrink w.2 s.2 (k := g) (by omega)
  have e := ends_pair hg hd ha hb
  refine ⟨split hh,split hl,
    ⟨_,_,scale_pow f.1 c (by
      rw [zpow_natCast]
      exact (ds.1.prod t).range (by decide) (by decide))⟩,
    ⟨_,_,scale_pow f.2 c (by
      rw [zpow_natCast]
      exact (ds.2.prod t).range (by decide) (by decide))⟩,
    ⟨_,_,w.1⟩,⟨_,_,w.2⟩,?_,?_,?_,?_,⟨_,_,e.1⟩,⟨_,_,e.2⟩⟩
  · rw [scaled_eq]
    exact ⟨_,_,p⟩
  · rw [scaled_eq]
    exact ⟨_,_,q⟩
  · rw [squares,scaled_eq]
    exact ⟨_,_,(mul p p ((i.prod i).range (by decide) (by decide))).1⟩
  · rw [squares,scaled_eq]
    exact ⟨_,_,(mul q q ((j.prod j).range (by decide) (by decide))).2⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval
