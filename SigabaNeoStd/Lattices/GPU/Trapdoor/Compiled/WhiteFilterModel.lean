import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFilterCode

/-!
# Register words of the binary64 filter in white_kernel

Instructions 54 to 59 compute the two endpoint words `Double.PTX.white d (22+sh)` from the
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

variable {d b l h sh : ℕ}

/-- The binary64 word of `2^-(22+sh)`, the immediate of instructions 55 and 57. -/
abbrev scaleWord (sh : ℕ) : ℕ := inverseBits (22+sh)

theorem scaleWord_lt (sh : ℕ) : scaleWord sh < 2^64 :=
  (Nat.mul_le_mul_right _ (Nat.sub_le 1023 (22+sh))).trans_lt (by decide)

/-- The operands of a multiplication by an immediate that is not a literal. -/
theorem sources_imm {ρ : PtxSym.SymRegs} {r k : ℕ} {x : UInt64}
    (hr : PtxSym.look ρ r = some x) (hk : k < 2^64) :
    PtxSym.Block.sources ρ [.reg r,.imm k] = some [x,UInt64.ofNat k] := by
  have e₁ : PtxSym.Block.src ρ (.reg r) = some x := hr
  have e₂ : PtxSym.Block.src ρ (.imm k) = some (UInt64.ofNat k) := by
    change cond (Nat.blt k 18446744073709551616) _ _ = _
    rw [show Nat.blt k 18446744073709551616 = true from Nat.ble_eq_true_of_le hk]
    rfl
  simp only [PtxSym.Block.sources,e₁,e₂]
  rfl

/-- The magnitude rounded down and scaled by `2^-(22+sh)`, in register 53. -/
def lowWord (sh d : ℕ) : ℕ := Double.PTX.shr (fromWord .rm d) (22+sh)

/-- The magnitude rounded up and scaled by `2^-(22+sh)`, in register 55. -/
def highWord (sh d : ℕ) : ℕ := Double.PTX.shr (fromWord .rp d) (22+sh)

/-- The two endpoint words of the filter, in registers 56 and 57. -/
def ends (sh d : ℕ) : ℕ × ℕ := Double.PTX.white d (22+sh)

theorem ends_fst (sh d : ℕ) :
    (PTX.alu .mul .rm).apply [lowWord sh d,lowWord sh d] = (ends sh d).1 := rfl

theorem ends_snd (sh d : ℕ) :
    (PTX.alu .mul .rp).apply [highWord sh d,highWord sh d] = (ends sh d).2 := rfl

/-- The argument of the white sampler at distance `d` and width `2^(22+sh)`. -/
def arg (sh d : ℕ) : Argument := .white d (2^(22+sh))

/-- The endpoint words read the two endpoints of the white argument exactly. -/
theorem pair (hs : sh ≤ 30) (hd : d < 2^64) :
    Pair (ends sh d) ((arg sh d).data.lo,(arg sh d).data.hi) :=
  white_eq (k := 22+sh) (by omega) hd

/-- The endpoints of the white argument are zero or at least `2^-195`, and ordered. -/
theorem separated (hs : sh ≤ 30) (d : ℕ) :
    Separated (arg sh d).data.lo ∧ Separated (arg sh d).data.hi ∧
    (arg sh d).data.lo ≤ (arg sh d).data.hi := by
  have e := (arg sh d).enclosure trivial
  have l := e.lower.1
  have u := e.upper.1
  have wide : ((2:ℝ)^(22+sh))^2 ≤ 2^194 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨?_,?_,e.lower.2.trans e.upper.1⟩
  all_goals
    by_cases a : d = 0
    · have eq : (arg sh d).value = 0 := by simp [arg,Argument.value,a]
      first
        | exact Or.inl (by linarith only [e.nonneg,eq,e.lower.2])
        | exact Or.inl (by linarith only [eq,u,e.upper.2])
    · have hnum : (1:ℝ) ≤ (d:ℝ)^2 := by
        have : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr a
        nlinarith
      have v : 1 / 2^194 ≤ (arg sh d).value := by
        rw [arg,Argument.value,div_pow]
        push_cast
        exact div_le_div₀ (by positivity) hnum (by positivity) wide
      first
        | exact Or.inr (by linarith only [v,l])
        | exact Or.inr (by linarith only [v,u])

/-- Every binary64 result of instructions 54 to 59 is specified and exact. -/
structure Words (sh d : ℕ) : Prop where
  down : (convertOp .rm).unspec [d] = none
  up : (convertOp .rp).unspec [d] = none
  downLt : fromWord .rm d < 2^64
  upLt : fromWord .rp d < 2^64
  low : Exact (lowWord sh d)
  high : Exact (highWord sh d)
  lower : Exact (ends sh d).1
  upper : Exact (ends sh d).2

theorem words (hs : sh ≤ 30) (hd : d < 2^64) : Words sh d := by
  obtain ⟨d₁,d₂,-,-⟩ := convertDown hd
  obtain ⟨u₁,u₂,-,-⟩ := convertUp hd
  have p := pair hs hd
  exact ⟨d₁,u₁,d₂,u₂,
    ⟨_,_,(shrink (fromWord_eq hd).1 (word_value hd).1 (k := 22+sh) (by omega)).1⟩,
    ⟨_,_,(shrink (fromWord_eq hd).2 (word_value hd).2 (k := 22+sh) (by omega)).1⟩,
    ⟨_,_,p.1⟩,⟨_,_,p.2⟩⟩

theorem ends_lt (sh d : ℕ) : (ends sh d).1 < 2^64 ∧ (ends sh d).2 < 2^64 :=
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
theorem test_white (hs : sh ≤ 30) (hd : d < 2^64) (hb : b ≤ 16) (p : PrefixBits) :
    test (ends sh d).1 (ends sh d).2 b p = (arg sh d).data.test b p := by
  obtain ⟨sl,su,hle⟩ := separated hs d
  have e := PTX.test_eq (pair hs hd) sl su hle hb p
  rwa [show bounds (arg sh d).data.lo (arg sh d).data.hi = (arg sh d).data from rfl] at e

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
