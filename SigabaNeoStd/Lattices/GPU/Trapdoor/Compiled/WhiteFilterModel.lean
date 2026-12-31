import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFilterCode

/-!
# Register words of the binary64 filter in white_kernel

Instructions 54 to 59 compute the two endpoint words `Double.PTX.white d 22` from the
candidate magnitude `d`. Instructions 60 to 153 evaluate `Double.PTX.test` on them at the
bucket `b`. This file names the words, shows that every binary64 instruction on them has
an exact result, and identifies the test with the filter of the white argument.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Filter
open Lachesis Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (convertOp convertDown
  convertUp)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

variable {d b l h : ℕ}

/-- The binary64 word of `2^-22`, the immediate of instructions 55 and 57. -/
abbrev scale22 : ℕ := 4508103226997866496

theorem scale22_eq : inverseBits 22 = scale22 := by decide +kernel

/-- The magnitude rounded down and scaled by `2^-22`, in register 53. -/
def lowWord (d : ℕ) : ℕ := shr (fromWord .rm d) 22

/-- The magnitude rounded up and scaled by `2^-22`, in register 55. -/
def highWord (d : ℕ) : ℕ := shr (fromWord .rp d) 22

/-- The two endpoint words of the filter, in registers 56 and 57. -/
def ends (d : ℕ) : ℕ × ℕ := Double.PTX.white d 22

theorem ends_fst (d : ℕ) : (PTX.alu .mul .rm).apply [lowWord d,lowWord d] = (ends d).1 := rfl

theorem ends_snd (d : ℕ) : (PTX.alu .mul .rp).apply [highWord d,highWord d] = (ends d).2 := rfl

/-- The argument of the white sampler at distance `d` and width `2^22`. -/
def arg (d : ℕ) : Argument := .white d (2^22)

/-- The endpoint words read the two endpoints of the white argument exactly. -/
theorem pair (hd : d < 2^64) : Pair (ends d) ((arg d).data.lo,(arg d).data.hi) :=
  white_eq (k := 22) (by decide) hd

/-- The endpoints of the white argument are zero or at least `2^-195`, and ordered. -/
theorem separated (d : ℕ) : Separated (arg d).data.lo ∧ Separated (arg d).data.hi ∧
    (arg d).data.lo ≤ (arg d).data.hi := by
  have e := (arg d).enclosure trivial
  have l := e.lower.1
  have u := e.upper.1
  refine ⟨?_,?_,e.lower.2.trans e.upper.1⟩
  all_goals
    by_cases a : (arg d).numerator = 0
    · have eq : (arg d).value = 0 := by rw [Argument.value_eq,a]; simp
      first
        | exact Or.inl (by linarith only [e.nonneg,eq,e.lower.2])
        | exact Or.inl (by linarith only [eq,u,e.upper.2])
    · have hd : (0:ℝ) < (arg d).denominator := by norm_num [arg,Argument.denominator]
      have hnum : (1:ℝ) ≤ (arg d).numerator := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr a
      have hden : ((arg d).denominator:ℝ) ≤ 2^194 := by
        norm_num [arg,Argument.denominator]
      have v : 1 / 2^194 ≤ (arg d).value := by
        rw [Argument.value_eq]
        exact div_le_div₀ (Nat.cast_nonneg _) hnum hd hden
      first
        | exact Or.inr (by linarith only [v,l])
        | exact Or.inr (by linarith only [v,u])

/-- Every binary64 result of instructions 54 to 59 is specified and exact. -/
structure Words (d : ℕ) : Prop where
  down : (convertOp .rm).unspec [d] = none
  up : (convertOp .rp).unspec [d] = none
  downLt : fromWord .rm d < 2^64
  upLt : fromWord .rp d < 2^64
  low : Exact (lowWord d)
  high : Exact (highWord d)
  lower : Exact (ends d).1
  upper : Exact (ends d).2

theorem words (hd : d < 2^64) : Words d := by
  obtain ⟨d₁,d₂,-,-⟩ := convertDown hd
  obtain ⟨u₁,u₂,-,-⟩ := convertUp hd
  have p := pair hd
  exact ⟨d₁,u₁,d₂,u₂,
    ⟨_,_,(shrink (fromWord_eq hd).1 (word_value hd).1 (k := 22) (by decide)).1⟩,
    ⟨_,_,(shrink (fromWord_eq hd).2 (word_value hd).2 (k := 22) (by decide)).1⟩,
    ⟨_,_,p.1⟩,⟨_,_,p.2⟩⟩

theorem ends_lt (d : ℕ) : (ends d).1 < 2^64 ∧ (ends d).2 < 2^64 :=
  ⟨alu_lt _ _ _,alu_lt _ _ _⟩

/-- A bound scaled by the factor `2^(26+b)` of the bucket `b`. -/
def scaledAt (b w : ℕ) : ℕ := (PTX.alu .mul .rn).apply [w,cvt 64 (factor b)]

/-- Every binary64 result of instructions 68 to 149 is specified and exact. -/
structure Arith (l h b : ℕ) : Prop where
  fin : Finite l h
  factor : (toDouble 64).unspec [factor b] = none
  upper : Exact (scaledAt b (sq l h 14).2)
  lower : Exact (scaledAt b (sq l h 14).1)

/-- Endpoint words in the range of `Double.PTX.test_eq` give exact results. -/
theorem arith {lo hi : ℝ} (inputs : Pair (l,h) (lo,hi)) (hl : Separated lo)
    (hh : Separated hi) (hle : lo ≤ hi) (hu : hi ≤ 64) (hb : b < 16) : Arith l h b := by
  have a := expWords_eq inputs hl hh hle hu
  have t := compare_range hl hh hle hu hb
  have k : 26+b ≤ 41 := by omega
  have s := scale a.1 k t.1
  have r := scale a.2 k t.2
  have hp : 2^(26+b) < 2^53 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [← factor_eq hb.le] at s r
  refine ⟨finite inputs hl hh hle hu,?_,⟨false,_,r⟩,⟨false,_,s⟩⟩
  rw [factor_eq hb.le]
  exact cvt_defined (cvt_eq (w := 64) (hp.trans (by decide)) hp)

/-- `Double.PTX.test` in the order of the kernel's branches. -/
theorem test_eq (l h b : ℕ) (p : PrefixBits) :
    test l h b p =
      if b = 16 ∨ ge64 l = 1 then some false
      else if lt64 h = 0 then if p.val = 0 then none else some false
      else if PTX.le (scaledAt b (sq l h 14).2) (cvt 32 p.val) = 1 then some false
      else if PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next p.val)) = 1 then some true
      else none := rfl

/-- The filter on the endpoint words is the filter of the white argument. -/
theorem test_white (hd : d < 2^64) (hb : b ≤ 16) (p : PrefixBits) :
    test (ends d).1 (ends d).2 b p = (arg d).data.test b p := by
  obtain ⟨sl,sh,hle⟩ := separated d
  have e := PTX.test_eq (pair hd) sl sh hle hb p
  rwa [show bounds (arg d).data.lo (arg d).data.hi = (arg d).data from rfl] at e

/-- Instruction 60 and instruction 152 compare a 32-bit register with a constant. -/
theorem eqTest {x k : ℕ} (hx : x < 2^32) (hk : k < 2^32) :
    (AluOp.setp .eq 32 true).apply [x,k] = if x = k then 1 else 0 := by
  rw [PtxSym.alu_setp_eq_32,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hk]

/-- Instruction 62 joins the two rejecting conditions. -/
theorem orFlag (b l : ℕ) :
    (AluOp.or 1).apply [if b = 16 then 1 else 0,ge64 l] =
      if b = 16 ∨ ge64 l = 1 then 1 else 0 := by
  by_cases g : ge64 l = 1
  · rw [g]
    by_cases e : b = 16 <;> simp [e,AluOp.apply]
  · rw [show ge64 l = 0 from fsetp_bit _ _ _ g]
    by_cases e : b = 16 <;> simp [e,AluOp.apply]

/-- Instruction 124 adds 26 to the bucket. -/
theorem amount_lt (b : ℕ) : (AluOp.add 32).apply [b,26] < 2^64 :=
  (Nat.mod_lt _ (by decide)).trans (by decide)

/-- Instruction 126 shifts one by that amount. -/
theorem factor_lt (b : ℕ) : factor b < 2^64 := Nat.mod_lt _ (by decide)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Filter
