import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeRawMatrixMul
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootHeaderLaunch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixLoads

/-!
# Instructions 40 to 96 of raw_matrix_mul_kernel: the setup of the inner product

A thread that passed the bounds test derives the reduction selector of its prime,
reads its first inner index and either skips the product when the index is past the
inner dimension or prepares the registers that the loop body reads. The preparation
ends with the float word whose approximate reciprocal line 93 takes.

| lines | instructions |
| --- | --- |
| 40..54 | bit length of the prime and the reduction selector in register 56 |
| 55 | bounds test, taken by every thread inside the output |
| 57..62 | inner index and the cleared accumulator |
| 63 | exit to line 907 when the inner index is past the inner dimension |
| 64..69 | row and column offsets and the two limb views |
| 70..92 | doubled prime and its float word |
| 93 | approximate reciprocal, not covered here |
| 94..96 | cleared accumulator and carry |
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Roots (modulus divisor)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {C : List PInstr} {pc : ℕ} {ρ L B σ : SymRegs}

/-- The registers the setup starts from at line 40. -/
def setupIn (aux : Bool) (i inner cols row col limb : ℕ) : SymRegs :=
  [(41,u (modulus aux)),(38,1),(5,u i),(6,0),(7,262144),(8,524288),(10,u inner),
    (11,u cols),(30,u row),(35,u col),(39,u (48*limb))]

/-- The registers both exits of the setup add. -/
def setupOut (i : ℕ) : SymRegs := [(56,63),(58,u i),(61,0),(62,0)]

/-- The registers the loop body reads on entry, before the reciprocal of line 93. -/
def setupLoop (aux : Bool) (i inner cols row col limb : ℕ) : SymRegs :=
  [(56,63),(58,u i),(61,0),(62,0),(63,u (row*inner)),(64,u (262144+48*limb)),
    (65,u (col*inner)),(66,1),(67,u cols),(68,u (524288+48*limb)),(88,divisor aux),(91,0)]

/-- The exit of lines 40 to 92. -/
def setupExit (i inner : ℕ) : ℕ := if i < inner then 93 else 907

/-- The registers at the exit of lines 40 to 92. -/
def setupRegs (aux : Bool) (i inner cols row col limb : ℕ) : SymRegs :=
  if i < inner then setupLoop aux i inner cols row col limb else setupOut i

/-! ## Rules under a frame of registers below 41 -/

/-- Arithmetic lines from the front `L` of the registers. `B` keeps every register of
`L` below 41. -/
private theorem slice (h : Abs s pc (L ++ ρ)) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (keep : ∀ r ∈ ρ, r.1 < 41) (n : ℕ)
    (len : ((C.drop pc).take n).length = n)
    (he : Roots.exec ((C.drop pc).take n) L = some σ) (live : Live σ B)
    (ok : σ.all (fun x => decide (41 ≤ x.1) || (look B x.1).isSome) = true) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+n) (B ++ ρ) := by
  obtain ⟨z,l,hz⟩ := steps (R := R) (M := M) (N := N) h hc hw n σ len he
  exact ⟨z,l,hz.sub (trim live ok keep)⟩

/-- The exit flag of register 59 is dropped after its branch. -/
private theorem unflag {x : UInt64} (free : look L 59 = none) (keep : ∀ r ∈ ρ, r.1 < 41) :
    ∀ r v, look (L ++ ρ) r = some v → look ((59,x)::L ++ ρ) r = some v := by
  intro r v hv
  change look ((59,x)::(L ++ ρ)) r = some v
  rw [look]
  cases hb : Nat.beq 59 r with
  | false => exact hv
  | true =>
    obtain rfl := Nat.eq_of_beq_eq_true hb
    rw [Roots.look_append,free] at hv
    have hv' : look ρ 59 = some v := hv
    have lt := keep _ (Roots.look_mem hv')
    omega

/-! ## Words -/

private theorem bitLength (a : Bool) :
    (AluOp.clz 64).apply ([u (modulus a)].map UInt64.toNat) = (33 : UInt64).toNat := by
  cases a <;> decide +kernel

private theorem leading (a : Bool) :
    (AluOp.clz 32).apply ([u (modulus a)].map UInt64.toNat) = (1 : UInt64).toNat := by
  cases a <;> decide +kernel

private theorem complement :
    (AluOp.not 64).apply ([(0 : UInt64)].map UInt64.toNat) =
      (18446744073709551615 : UInt64).toNat := by
  decide +kernel

private theorem index {i : ℕ} (hi : i < 4) : low32 (u i) = u i := low32_ofNat (by omega)

private theorem past {i inner : ℕ} (hi : i < 4) (hn : inner < 2^32) :
    (if (u inner).toNat ≤ (low32 (u i)).toNat then (1 : UInt64) else 0) =
      if inner ≤ i then 1 else 0 := by
  rw [index hi,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]

private theorem base (b : ℕ) (limb : ℕ) : u b + u (48*limb) = u (b+48*limb) :=
  (UInt64.ofNat_add _ _).symm

private theorem scaled (a b : ℕ) : u a * u b = u (a*b) := (UInt64.ofNat_mul _ _).symm

set_option hygiene false in
local macro "live" : tactic =>
  `(tactic| repeat first | exact trivial | refine ⟨rfl,?_⟩ | refine ⟨by cases aux <;> rfl,?_⟩)

/-! ## The lines -/

/-- Lines 40 to 54: the reduction selector of register 56. -/
private theorem selector (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (aux : Bool) {i inner cols row col limb : ℕ}
    (keep : ∀ r ∈ ρ, r.1 < 41)
    (h : Abs s 40 (setupIn aux i inner cols row col limb ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 55 ((56,63)::setupIn aux i inner cols row col limb ++ ρ) := by
  obtain ⟨_,r₁,h₁⟩ := opStep (R := R) (M := M) (N := N) h hc hw (o := .clz 64) rfl
    [u (modulus aux)] rfl rfl rfl 33 (bitLength aux)
  obtain ⟨_,r₂,h₂⟩ := slice (R := R) (M := M) (N := N)
    (B := (53,0)::(51,0)::(50,1)::setupIn aux i inner cols row col limb) h₁ hc hw keep 11
    rfl rfl (by live) rfl
  obtain ⟨_,r₃,h₃⟩ := opStep (R := R) (M := M) (N := N) h₂ hc hw (o := .not 64) rfl
    [0] rfl rfl rfl 18446744073709551615 complement
  obtain ⟨z,r₄,h₄⟩ := slice (R := R) (M := M) (N := N)
    (B := (56,63)::setupIn aux i inner cols row col limb) h₃ hc hw keep 2 rfl rfl (by live)
    rfl
  exact ⟨z,r₁.before (r₂.before (r₃.before r₄)),h₄⟩

/-- Lines 55 to 62: the bounds test, the inner index and the cleared accumulator. -/
private theorem enter (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (aux : Bool) {i inner cols row col limb : ℕ}
    (hi : i < 4) (hinner : inner < 2^32) (keep : ∀ r ∈ ρ, r.1 < 41)
    (h : Abs s 55 ((56,63)::setupIn aux i inner cols row col limb ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 63 ((59,if inner ≤ i then 1 else 0)::
        (setupOut i ++ setupIn aux i inner cols row col limb) ++ ρ) := by
  obtain ⟨_,r₁,h₁⟩ := taken (R := R) (M := M) (N := N) h hc (dest := 57) (p := 38) (v := 1)
    rfl rfl (by decide)
  obtain ⟨z,r₂,h₂⟩ := slice (R := R) (M := M) (N := N)
    (B := (59,if inner ≤ i then 1 else 0)::
      (setupOut i ++ setupIn aux i inner cols row col limb)) h₁ hc hw keep 6 rfl rfl
    ⟨congrArg some (past hi hinner),rfl,congrArg some (index hi),by live⟩ rfl
  exact ⟨z,r₁.before r₂,h₂⟩

/-- Lines 64 to 92: the offsets, the limb views and the float word of the doubled
prime. -/
private theorem prepare (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (aux : Bool) {i inner cols row col limb : ℕ}
    (keep : ∀ r ∈ ρ, r.1 < 41)
    (h : Abs s 64 ((setupOut i ++ setupIn aux i inner cols row col limb) ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 93 ((setupLoop aux i inner cols row col limb ++
        setupIn aux i inner cols row col limb) ++ ρ) := by
  have hm := Roots.modulus_lt aux
  let views : SymRegs := [(63,u (row*inner)),(64,u (262144+48*limb)),(65,u (col*inner)),
    (66,1),(67,u cols),(68,u (524288+48*limb))] ++
      (setupOut i ++ setupIn aux i inner cols row col limb)
  obtain ⟨_,r₁,h₁⟩ := slice (R := R) (M := M) (N := N)
    (B := (72,0)::(74,u (modulus aux))::(75,0)::(76,96)::views) h hc hw keep 14 rfl rfl
    ⟨rfl,by cases aux <;> rfl,by cases aux <;> rfl,by cases aux <;> rfl,
      congrArg some (scaled row inner),congrArg some (base 262144 limb),
      congrArg some (scaled col inner),rfl,rfl,congrArg some (base 524288 limb),by live⟩ rfl
  obtain ⟨_,r₂,h₂⟩ := opStep (R := R) (M := M) (N := N) h₁ hc hw (o := .clz 32) rfl
    [u (modulus aux)] rfl rfl rfl 1 (leading aux)
  obtain ⟨_,r₃,h₃⟩ := slice (R := R) (M := M) (N := N)
    (B := (78,97)::(72,0)::(74,u (modulus aux))::(75,0)::views) h₂ hc hw keep 1 rfl rfl
    (by live) rfl
  obtain ⟨_,r₄,h₄⟩ := opStep (R := R) (M := M) (N := N) h₃ hc hw (o := .shf false false)
    rfl [0,u (modulus aux),97] rfl rfl rfl (u (2*modulus aux)) (Roots.shiftHigh hm)
  obtain ⟨_,r₅,h₅⟩ := opStep (R := R) (M := M) (N := N) h₄ hc hw (o := .shf false false)
    rfl [0,0,97] rfl rfl rfl 0 rfl
  obtain ⟨_,r₆,h₆⟩ := opStep (R := R) (M := M) (N := N) h₅ hc hw (o := .shf false false)
    rfl [0,0,97] rfl rfl rfl 0 rfl
  obtain ⟨_,r₇,h₇⟩ := slice (R := R) (M := M) (N := N)
    (B := (86,63)::(85,17185)::(79,u (2*modulus aux))::(78,97)::views) h₆ hc hw keep 5
    rfl rfl (by live) rfl
  obtain ⟨_,r₈,h₈⟩ := opStep (R := R) (M := M) (N := N) h₇ hc hw (o := .prmt) rfl
    [u (2*modulus aux),63,17185] rfl rfl rfl (divisor aux) (Roots.permuted aux)
  obtain ⟨z,r₉,h₉⟩ := slice (R := R) (M := M) (N := N)
    (B := setupLoop aux i inner cols row col limb ++ setupIn aux i inner cols row col limb)
    h₈ hc hw keep 4 rfl rfl (by live) rfl
  exact ⟨z,r₁.before (r₂.before (r₃.before (r₄.before (r₅.before (r₆.before (r₇.before
    (r₈.before r₉))))))),h₉⟩

/-- Lines 40 to 92 of a thread inside the output, for the inner index `i` of its first
term. The lines stop before the reciprocal of line 93 when `i` is an inner index and
leave for line 907 otherwise. Every register of the frame is kept. -/
theorem setup (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (aux : Bool) {i inner cols row col limb : ℕ}
    (hi : i < 4) (hinner : inner < 2^32)
    (keep : ∀ r ∈ ρ, r.1 < 41 ∧ r.1 ≠ 6 ∧ r.1 ≠ 7 ∧ r.1 ≠ 8 ∧ r.1 ≠ 10 ∧ r.1 ≠ 11 ∧
      r.1 ≠ 30 ∧ r.1 ≠ 35 ∧ r.1 ≠ 38 ∧ r.1 ≠ 39 ∧ r.1 ≠ 5)
    (h : Abs s 40 (setupIn aux i inner cols row col limb ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (setupExit i inner) (setupRegs aux i inner cols row col limb ++
        (setupIn aux i inner cols row col limb ++ ρ)) := by
  have below : ∀ r ∈ ρ, r.1 < 41 := fun r hr => (keep r hr).1
  obtain ⟨_,r₁,h₁⟩ := selector (R := R) (M := M) (N := N) hc hw aux below h
  obtain ⟨a,r₂,h₂⟩ := enter (R := R) (M := M) (N := N) hc hw aux hi hinner below h₁
  by_cases lt : i < inner
  · rw [ite_eq_right (Nat.not_le.mpr lt)] at h₂
    obtain ⟨b,r₃,h₃⟩ := fall (R := R) (M := M) (N := N) h₂ hc (dest := 907) (p := 59) rfl rfl
    obtain ⟨z,r₄,h₄⟩ := prepare (R := R) (M := M) (N := N) hc hw aux below
      (h₃.sub (unflag rfl below))
    rw [setupExit,setupRegs,ite_eq_left lt,ite_eq_left lt,← List.append_assoc]
    exact ⟨z,r₁.before (r₂.before (r₃.before r₄)),h₄⟩
  · rw [ite_eq_left (Nat.le_of_not_lt lt)] at h₂
    obtain ⟨z,r₃,h₃⟩ := taken (R := R) (M := M) (N := N) h₂ hc (dest := 907) (p := 59)
      (v := 1) rfl rfl (by decide)
    rw [setupExit,setupRegs,ite_eq_right lt,ite_eq_right lt,← List.append_assoc]
    exact ⟨z,r₁.before (r₂.before r₃),h₃.sub (unflag rfl below)⟩

/-- Lines 94 to 96 clear registers 60 to 62 from register 91. Every other listed
register is kept. -/
theorem setupClear (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (zero : look ρ 91 = some 0)
    (keep : ∀ r ∈ ρ, r.1 < 60 ∨ 62 < r.1) (h : Abs s 94 ρ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 97 ([(60,0),(61,0),(62,0)] ++ ρ) := by
  have start : Abs s 94 ([(91,0)] ++ ρ) := expose ⟨zero,trivial⟩ h
  obtain ⟨z,l,hz⟩ := steps (R := R) (M := M) (N := N) start hc hw 3 _ rfl rfl
  refine ⟨z,l,hz.sub fun r v hv => ?_⟩
  rw [Roots.look_append] at hv
  cases ho : look [(60,(0 : UInt64)),(61,0),(62,0)] r with
  | some x =>
    rw [ho] at hv
    cases hv
    have m := Roots.look_mem ho
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  | none =>
    rw [ho] at hv
    have hv' : look ρ r = some v := hv
    have away := keep _ (Roots.look_mem hv')
    have e60 : Nat.beq 60 r = false := by
      cases hb : Nat.beq 60 r with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true hb; omega
    have e61 : Nat.beq 61 r = false := by
      cases hb : Nat.beq 61 r with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true hb; omega
    have e62 : Nat.beq 62 r = false := by
      cases hb : Nat.beq 62 r with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true hb; omega
    change look ((60,(0 : UInt64))::(62,0)::(61,0)::(91,0)::ρ) r = some v
    rw [look,e60,look,e62,look,e61,look]
    cases hb : Nat.beq 91 r with
    | false => exact hv
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      rw [zero] at hv'
      exact hv'

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
