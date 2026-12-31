import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReciprocalModel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Normal

/-!
# Register words of the filter endpoints in gadget_kernel

The gadget kernel builds the two endpoint words of `Double.PTX.test` twice. Instructions
288 to 301 build them for the lift, from the distance words in registers 243 and 242 and
the reciprocal pair in registers 177 and 185. Instructions 2745 to 2758 build them for a
digit, from the distance words in registers 2451 and 2450 and the reciprocal pair in
registers 2398 and 2392. Both blocks convert the distance as a two-word integer, scale it
by `2^-4`, square it downward and upward and multiply by the outward reciprocals.

This file names the register words, identifies the endpoints with
`Double.PTX.inputsOf (Argument.gadget d a b 16)`, and shows that every binary64
instruction of the block is specified and has an exact result. It also states the facts
that `Double.PTX.test` needs on the endpoints.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval
open Lachesis Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal (scale64 Split split)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

variable {d a b k lo hi : ℕ}

/-! ## The register words -/

/-- The binary64 word of `2^-4`, the immediate that divides by the width 16. -/
abbrev scale4 : ℕ := 4589168020290535424

theorem scale4_eq : inverseBits 4 = scale4 := by decide +kernel

/-- The high distance word, converted in mode `m` and scaled by `2^64`. -/
def top (m : Mode) (d : ℕ) : ℕ := (PTX.alu .mul .rn).apply [fromWord m (d / 2^64),scale64]

/-- The distance, converted in mode `m` as a two-word integer. -/
def whole (m : Mode) (d : ℕ) : ℕ := (PTX.alu .add m).apply [top m d,fromWord m (d % 2^64)]

/-- The converted distance, divided by the width 16. -/
def scaled (m : Mode) (d : ℕ) : ℕ := (PTX.alu .mul .rn).apply [whole m d,scale4]

/-- The lower and the upper square of the scaled distance. -/
def squares (d : ℕ) : ℕ × ℕ :=
  ((PTX.alu .mul .rm).apply [scaled .rm d,scaled .rm d],
   (PTX.alu .mul .rp).apply [scaled .rp d,scaled .rp d])

/-- The two endpoint words of the filter. -/
def ends (d a b : ℕ) : ℕ × ℕ :=
  ((PTX.alu .mul .rm).apply [(squares d).1,(Reciprocal.pair a b).1],
   (PTX.alu .mul .rp).apply [(squares d).2,(Reciprocal.pair a b).2])

theorem whole_eq (m : Mode) (d : ℕ) : whole m d = splitWord m d := rfl

theorem scaled_eq (m : Mode) (d : ℕ) : scaled m d = shr (splitWord m d) 4 := by
  rw [shr,scale4_eq]
  rfl

theorem squares_eq (d : ℕ) : squares d = based (splitWord .rm d) (splitWord .rp d) 4 := by
  rw [squares,scaled_eq,scaled_eq]
  rfl

theorem squares_fst (d : ℕ) :
    (PTX.alu .mul .rm).apply [scaled .rm d,scaled .rm d] = (squares d).1 := rfl

theorem squares_snd (d : ℕ) :
    (PTX.alu .mul .rp).apply [scaled .rp d,scaled .rp d] = (squares d).2 := rfl

theorem ends_fst (d a b : ℕ) :
    (PTX.alu .mul .rm).apply [(squares d).1,(Reciprocal.pair a b).1] = (ends d a b).1 := rfl

theorem ends_snd (d a b : ℕ) :
    (PTX.alu .mul .rp).apply [(squares d).2,(Reciprocal.pair a b).2] = (ends d a b).2 := rfl

theorem top_lt (m : Mode) (d : ℕ) : top m d < 2^64 := alu_lt _ _ _

theorem whole_lt (m : Mode) (d : ℕ) : whole m d < 2^64 := alu_lt _ _ _

theorem scaled_lt (m : Mode) (d : ℕ) : scaled m d < 2^64 := alu_lt _ _ _

theorem squares_lt (d : ℕ) : (squares d).1 < 2^64 ∧ (squares d).2 < 2^64 :=
  ⟨alu_lt _ _ _,alu_lt _ _ _⟩

theorem ends_lt (d a b : ℕ) : (ends d a b).1 < 2^64 ∧ (ends d a b).2 < 2^64 :=
  ⟨alu_lt _ _ _,alu_lt _ _ _⟩

/-! ## The two distance words -/

/-- The low word of a distance given by its two words. -/
theorem join_low (hl : lo < 2^64) : (hi*2^64 + lo) % 2^64 = lo := by omega

/-- The high word of a distance given by its two words. -/
theorem join_high (hl : lo < 2^64) : (hi*2^64 + lo) / 2^64 = hi := by omega

/-- Two register words form a distance below `2^128`. -/
theorem join_lt (hl : lo < 2^64) (hh : hi < 2^64) : hi*2^64 + lo < 2^128 := by omega

/-! ## The model -/

/-- The argument of the gadget sampler at distance `d`, factors `a` and `b` and width 16. -/
def arg (d a b : ℕ) : Argument := .gadget d a b 16

/-- The endpoint words are the endpoint words of the model at width `2^4`. -/
theorem ends_gadget (ha : a < 2^64) (hb : b < 2^64) : ends d a b = PTX.gadget d a b 4 := by
  rw [ends,squares_eq]
  exact Reciprocal.gadget_eq ha hb

/-- The endpoint words are the inputs that the scalar sampler passes to `Double.PTX.test`. -/
theorem ends_eq (ha : a < 2^64) (hb : b < 2^64) : ends d a b = inputsOf (arg d a b) := by
  rw [ends_gadget ha hb]
  rfl

/-- The argument has the format of a scalar gadget candidate. -/
theorem fits (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) :
    Fits (arg d a b) := ⟨hd,ha,hb,4,by decide,rfl⟩

theorem valid (ha : 0 < a) (hb : 0 < b) : (arg d a b).valid := ⟨ha,hb⟩

/-- The endpoint words read the two endpoints of the gadget argument exactly. -/
theorem ends_pair (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) :
    Pair (ends d a b) ((arg d a b).data.lo,(arg d a b).data.hi) := by
  rw [ends_eq ha.2 hb.2]
  exact inputsOf_eq (fits hd ha hb)

/-- The endpoints of the gadget argument are zero or at least `2^-195`, and ordered. -/
theorem separated (d : ℕ) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) :
    Separated (arg d a b).data.lo ∧ Separated (arg d a b).data.hi ∧
      (arg d a b).data.lo ≤ (arg d a b).data.hi := by
  have e := (arg d a b).enclosure (valid ha.1 hb.1)
  have l := e.lower.1
  have u := e.upper.1
  have ab : a*b < 2^64*2^64 := Nat.mul_lt_mul'' ha.2 hb.2
  have den : (arg d a b).denominator = (a*b)*(16*16) := rfl
  have pos : 0 < (arg d a b).denominator := by
    rw [den]
    exact Nat.mul_pos (Nat.mul_pos ha.1 hb.1) (by decide)
  have top : (arg d a b).denominator ≤ 2^194 := by
    rw [den]
    omega
  refine ⟨?_,?_,e.lower.2.trans e.upper.1⟩
  all_goals
    by_cases z : (arg d a b).numerator = 0
    · have eq : (arg d a b).value = 0 := by rw [Argument.value_eq,z]; simp
      first
        | exact Or.inl (by linarith only [e.nonneg,eq,e.lower.2])
        | exact Or.inl (by linarith only [eq,u,e.upper.2])
    · have hd : (0:ℝ) < (arg d a b).denominator := by exact_mod_cast pos
      have hnum : (1:ℝ) ≤ (arg d a b).numerator := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
      have hden : ((arg d a b).denominator:ℝ) ≤ 2^194 := by exact_mod_cast top
      have v : 1 / 2^194 ≤ (arg d a b).value := by
        rw [Argument.value_eq]
        exact div_le_div₀ (Nat.cast_nonneg _) hnum hd hden
      first
        | exact Or.inr (by linarith only [v,l])
        | exact Or.inr (by linarith only [v,u])

/-- The filter on the endpoint words is the filter of the gadget argument, at every
bucket. -/
theorem test_gadget (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64)
    (hk : k ≤ 16) (p : PrefixBits) :
    test (ends d a b).1 (ends d a b).2 k p = (arg d a b).data.test k p := by
  obtain ⟨sl,sh,hle⟩ := separated d ha hb
  have e := PTX.test_eq (ends_pair hd ha hb) sl sh hle hk p
  rwa [show bounds (arg d a b).data.lo (arg d a b).data.hi = (arg d a b).data from rfl] at e

/-! ## Exact results -/

/-- Every binary64 result of the block is specified and exact. -/
structure Words (d a b : ℕ) : Prop where
  high : Split (d / 2^64)
  low : Split (d % 2^64)
  topDown : Exact (top .rm d)
  topUp : Exact (top .rp d)
  wholeDown : Exact (whole .rm d)
  wholeUp : Exact (whole .rp d)
  scaledDown : Exact (scaled .rm d)
  scaledUp : Exact (scaled .rp d)
  squareDown : Exact (squares d).1
  squareUp : Exact (squares d).2
  lower : Exact (ends d a b).1
  upper : Exact (ends d a b).2

theorem words (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) :
    Words d a b := by
  have hh : d / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hd
  have hl : d % 2^64 < 2^64 := Nat.mod_lt _ (by positivity)
  have f := fromWord_eq hh
  have ds := (Span.int hh).rnd
  have t : Span 0 64 ((2:ℝ)^64) := Or.inr (by norm_num)
  have c : Represents false scale64 ((2:ℝ)^((64:ℕ):ℤ)) :=
    ⟨2^52,12,by decide +kernel,by norm_num⟩
  have w := splitWord_eq hd
  have s := Span.split hd
  obtain ⟨p,i⟩ := shrink w.1 s.1 (k := 4) (by decide)
  obtain ⟨q,j⟩ := shrink w.2 s.2 (k := 4) (by decide)
  have e := ends_pair hd ha hb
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
