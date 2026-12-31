import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftFix

/-!
# Word arithmetic of the two-word distance in gadget_kernel

`GadgetStream::sample` in `cuda/gaussian.cuh` forms, at each of its two centres, the scaled
distance `|(z - f) * D - rem|` between a candidate `z` and the centre `f + rem / D`. The
compiled kernel multiplies the 64-bit difference by the denominator, subtracts the two-word
remainder with a borrow chain and takes the absolute value with a sign mask. The product is
compiled differently at the two centres, and the twenty-six instructions after it differ
only in their register numbers.

This file holds the arithmetic of the two products, the shared suffix as an instruction
list over its register numbers, the arithmetic of the suffix, and a lane trace that keeps
every register a block does not write. Two-word values pass through 128-bit registers, so
the proofs run on the natural-number registers of `GadgetLiftFix`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open LiftFix (Words word exec exec_sound targets Holds Yields Covers lo hi widen narrow
  sub_words)
open Sum.DecisionFirst.FP (look_mem)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## The distance -/

/-- The scaled distance `|x * D - rem|` of a difference `x` from a remainder `rem / D`. -/
def distance (x : ℤ) (D rem : ℕ) : ℕ := (x * D - rem).natAbs

/-- The distance of a 64-bit difference fits in two words with a clear top bit. -/
theorem distance_lt {x : ℤ} {D rem : ℕ} (hx : -2^63 ≤ x ∧ x < 2^63) (hD : D < 2^63)
    (hr : rem < D) : distance x D rem < 2^127 := by
  have up : x * D ≤ 2^63 * (D:ℤ) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have down : -2^63 * (D:ℤ) ≤ x * D := Int.mul_le_mul_of_nonneg_right hx.1 (by omega)
  unfold distance
  omega

/-! ## The products -/

/-- The signed reading of the word of a 64-bit integer. -/
theorem signed {x : ℤ} (hx : -2^63 ≤ x ∧ x < 2^63) : Lachesis.toInt 64 (lo x) = x := by
  unfold Lachesis.toInt lo ofInt
  split <;> omega

/-- The word of a 64-bit integer times a natural number, as an integer. -/
theorem scaled {x : ℤ} (hx : -2^63 ≤ x ∧ x < 2^63) (D : ℕ) :
    ((lo x * D : ℕ) : ℤ) = x * D + (if x < 0 then 2^64 * (D:ℤ) else 0) := by
  have e : ((lo x : ℕ) : ℤ) = x + (if x < 0 then 2^64 else 0) := by
    unfold lo ofInt
    split <;> omega
  rw [Int.natCast_mul,e]
  split <;> ring

/-- The 64-bit subtraction of two integer words. -/
theorem difference (z f : ℤ) : (AluOp.sub 64).apply [lo z,lo f] = lo (z - f) := by
  simp only [AluOp.apply,lo,ofInt]
  omega

/-- The low word of the product at both centres. -/
theorem product_low {x : ℤ} (hx : -2^63 ≤ x ∧ x < 2^63) (D : ℕ) :
    (AluOp.mulLo 64).apply [lo x,D] = lo (x * D) := by
  have e := scaled hx D
  simp only [AluOp.apply]
  generalize x * (D:ℤ) = p at e ⊢
  generalize lo x * D = n at e
  unfold lo ofInt
  split at e <;> omega

/-- The signed high word of the product at the lift centre. -/
theorem product_high {x : ℤ} {D : ℕ} (hx : -2^63 ≤ x ∧ x < 2^63) (hD : D < 2^63) :
    (AluOp.mulHi 64 true).apply [lo x,D] = hi (x * D) := by
  have d : Lachesis.toInt 64 D = D := by
    unfold Lachesis.toInt
    split <;> omega
  simp only [AluOp.apply,Lachesis.product,ite_true,signed hx,d]

/-- The sign mask of a 64-bit integer. -/
theorem sign_mask {x : ℤ} (hx : -2^63 ≤ x ∧ x < 2^63) :
    (AluOp.shr 64 true).apply [lo x,63] = if x < 0 then 2^64 - 1 else 0 := by
  have m : Nat.min (63 % 2^32) 64 = 63 := by decide
  simp only [AluOp.apply,ite_true,signed hx,m]
  unfold ofInt
  split <;> omega

/-- The high word of the product at the digit centres: the unsigned high word corrected by
the sign mask times the denominator. -/
theorem product_split {x : ℤ} {D : ℕ} (hx : -2^63 ≤ x ∧ x < 2^63) (hD : D < 2^63) :
    (AluOp.add 64).apply [(AluOp.mulHi 64 false).apply [lo x,D],
      (AluOp.mulLo 64).apply [(AluOp.shr 64 true).apply [lo x,63],D]] = hi (x * D) := by
  have e := scaled hx D
  have up : x * D ≤ 2^63 * (D:ℤ) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have down : -2^63 * (D:ℤ) ≤ x * D := Int.mul_le_mul_of_nonneg_right hx.1 (by omega)
  have l : lo x < 2^64 := by unfold lo ofInt; omega
  rw [sign_mask hx]
  simp only [AluOp.apply,Lachesis.product,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt l,
    Nat.mod_eq_of_lt (show D < 2^64 by omega)]
  generalize x * (D:ℤ) = p at e up down ⊢
  generalize lo x * D = n at e
  unfold hi ofInt
  split at e
  · rw [ite_eq_left (by assumption)]
    omega
  · rw [ite_eq_right (by assumption)]
    omega

/-! ## The suffix -/

/-- The twenty-six instructions after the product. The product is in registers `p` and `q`,
the remainder in registers `r` and `h`, and the block writes register 40 and registers `b`
to `b + 18`. The distance arrives in registers `b + 17` and `b + 18`. -/
def suffix (p q r h b : ℕ) : List PInstr :=
  [(none,.alu (.cvt 128 64 false) (b+1) [.reg p]),
   (none,.alu (.cvt 128 64 false) (b+2) [.reg r]),
   (none,.alu (.sub 128) (b+3) [.reg (b+1),.reg (b+2)]),
   (none,.alu (.setp .ge 128 false) 40 [.reg (b+1),.reg (b+2)]),
   (none,.alu (.cvt 64 128 false) b [.reg (b+3)]),
   (none,.alu (.cvt 128 64 false) (b+5) [.reg q]),
   (none,.alu (.cvt 128 64 false) (b+6) [.reg h]),
   (none,.alu (.sub 128) (b+7) [.imm 1,.reg 40]),
   (none,.alu (.add 128) (b+6) [.reg (b+6),.reg (b+7)]),
   (none,.alu (.sub 128) (b+7) [.reg (b+5),.reg (b+6)]),
   (none,.alu (.setp .ge 128 false) 40 [.reg (b+5),.reg (b+6)]),
   (none,.alu (.cvt 64 128 false) (b+4) [.reg (b+7)]),
   (none,.alu (.shr 64 true) (b+8) [.reg (b+4),.imm 63]),
   (none,.alu (.cvt 128 64 false) (b+10) [.reg b]),
   (none,.alu (.cvt 128 64 false) (b+11) [.reg (b+8)]),
   (none,.alu (.add 128) (b+12) [.reg (b+10),.reg (b+11)]),
   (none,.alu (.setp .ge 128 false) 40 [.reg (b+12),.imm 18446744073709551616]),
   (none,.alu (.cvt 64 128 false) (b+9) [.reg (b+12)]),
   (none,.alu (.cvt 128 64 false) (b+14) [.reg (b+4)]),
   (none,.alu (.cvt 128 64 false) (b+15) [.reg (b+8)]),
   (none,.alu (.add 128) (b+15) [.reg (b+15),.reg 40]),
   (none,.alu (.add 128) (b+16) [.reg (b+14),.reg (b+15)]),
   (none,.alu (.setp .ge 128 false) 40 [.reg (b+16),.imm 18446744073709551616]),
   (none,.alu (.cvt 64 128 false) (b+13) [.reg (b+16)]),
   (none,.alu (.xor 64) (b+17) [.reg (b+9),.reg (b+8)]),
   (none,.alu (.xor 64) (b+18) [.reg (b+13),.reg (b+8)])]

/-- A word against the all-ones mask. -/
theorem xor_ones {x : ℕ} (hx : x < 2^64) : x ^^^ (2^64 - 1) = 2^64 - 1 - x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 2^64 - 1 - x = 2^64 - (x + 1) by omega,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_succ hx]
  by_cases c : i < 64
  · simp [c]
  · have z : x.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [c,z]

private def lowSum (x mask : ℕ) :=
  (AluOp.add 128).apply [widen.apply [x],widen.apply [mask]]

private def highSum (x y mask : ℕ) :=
  (AluOp.add 128).apply [widen.apply [y],(AluOp.add 128).apply [widen.apply [mask],
    (AluOp.setp .ge 128 false).apply [lowSum x mask,2^64]]]

private theorem sign_add (B : ℤ) {m : ℕ} (hm : m = 0 ∨ m = 2^64-1) :
    narrow.apply [lowSum (lo B) m] = lo (B + (if m = 0 then 0 else -1)) ∧
    narrow.apply [highSum (lo B) (hi B) m] = hi (B + (if m = 0 then 0 else -1)) := by
  simp only [highSum,lowSum,AluOp.apply,Cmp.on,Cmp.test,ofInt,lo,hi,
    Bool.false_eq_true,ite_false]
  constructor
  · rcases hm with rfl | rfl <;> norm_num <;> omega
  · rcases hm with rfl | rfl <;>
      split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;>
      simp only [ite_true,ite_false,show ¬ 2^64 - 1 = (0:ℕ) by decide] <;> omega

private theorem flip {x : ℕ} (hx : x < 2^64) :
    (AluOp.xor 64).apply [x,2^64-1] = 2^64-1-x := by
  simp only [AluOp.apply,xor_ones hx]
  omega

private theorem flip_neg {B : ℤ} (n : B < 0) (l : -2^127 < B) :
    (AluOp.xor 64).apply [lo (B + -1),2^64-1] = B.natAbs % 2^64 ∧
    (AluOp.xor 64).apply [hi (B + -1),2^64-1] = B.natAbs / 2^64 := by
  rw [flip (by unfold lo ofInt; omega),flip (by unfold hi ofInt; omega)]
  unfold hi lo ofInt
  omega

private theorem keep_pos {B : ℤ} (n : ¬B < 0) (h : B < 2^127) :
    (AluOp.xor 64).apply [lo (B + 0),0] = B.natAbs % 2^64 ∧
    (AluOp.xor 64).apply [hi (B + 0),0] = B.natAbs / 2^64 := by
  simp only [AluOp.apply,Nat.xor_zero,lo,hi,ofInt]
  omega

/-- The sign mask, the carry chain and the two exclusive ors of the suffix: the two words of
the absolute value of a two-word integer. -/
theorem magnitude_words {B : ℤ} (hB : -2^127 < B ∧ B < 2^127) :
    (AluOp.xor 64).apply [narrow.apply [(AluOp.add 128).apply [widen.apply [lo B],
        widen.apply [(AluOp.shr 64 true).apply [hi B,63]]]],
      (AluOp.shr 64 true).apply [hi B,63]] = B.natAbs % 2^64 ∧
    (AluOp.xor 64).apply [narrow.apply [(AluOp.add 128).apply [widen.apply [hi B],
        (AluOp.add 128).apply [widen.apply [(AluOp.shr 64 true).apply [hi B,63]],
          (AluOp.setp .ge 128 false).apply [(AluOp.add 128).apply [widen.apply [lo B],
            widen.apply [(AluOp.shr 64 true).apply [hi B,63]]],18446744073709551616]]]],
      (AluOp.shr 64 true).apply [hi B,63]] = B.natAbs / 2^64 := by
  have top : -2^63 ≤ B / 2^64 ∧ B / 2^64 < 2^63 := by omega
  have neg : B / 2^64 < 0 ↔ B < 0 := by omega
  have mask : (AluOp.shr 64 true).apply [hi B,63] = if B < 0 then 2^64-1 else 0 := by
    rw [show hi B = lo (B / 2^64) from rfl,sign_mask top]
    simp only [neg]
  rw [mask]
  generalize hm : (if B < 0 then 2^64-1 else 0 : ℕ) = m
  have eq := sign_add B (m := m) (by rw [← hm]; split <;> simp)
  change (AluOp.xor 64).apply [narrow.apply [lowSum (lo B) m],m] = _ ∧
    (AluOp.xor 64).apply [narrow.apply [highSum (lo B) (hi B) m],m] = _
  rw [eq.1,eq.2,← hm]
  by_cases n : B < 0
  · rw [ite_eq_left n,ite_eq_right (by decide)]
    exact flip_neg n hB.1
  · rw [ite_eq_right n,ite_eq_left rfl]
    exact keep_pos n hB.2

/-! ## Lanes that keep the registers they do not write -/

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr} {ρ σ : Words}

/-- A lane has reached `pc` without a store, holding `ρ` and every register outside `W`. -/
def Trace (P : Machine T) (t : T) (R : WriteSet) (M N : Mem) (W : ℕ → Bool) (s : Thread)
    (pc : ℕ) (ρ : Words) : Prop :=
  ∃ z, Lane P t R M N s z blank ∧ Holds z pc ρ ∧ ∀ r, W r = false → z.regs r = s.regs r

/-- A thread that holds its registers is a trace of no instruction. -/
theorem Trace.start (W : ℕ → Bool) (h : Holds s pc ρ) : Trace P t R M N W s pc ρ :=
  ⟨s,Lane.nil s,h,fun _ _ => rfl⟩

/-- Extend a trace by a straight ALU segment whose targets are all in `W`. -/
theorem Trace.run {W : ℕ → Bool} {n : ℕ} (r : Trace P t R M N W s pc ρ)
    (hc : (P.env t).code = C) (is : List PInstr)
    (code : ∀ j (hj : j < is.length), C[pc+j]? = some is[j]) (len : is.length = n)
    (wr : (targets is).all W = true) (y : Yields is ρ σ) :
    Trace P t R M N W s (pc+n) σ := by
  obtain ⟨a,l,ha,keep⟩ := r
  obtain ⟨τ,e,cov⟩ := y
  obtain ⟨z,more,hz,fr⟩ := exec_sound (R := R) (M := M) (N := N) hc is ha code e
  refine ⟨z,l.before more,⟨hz.fault,len ▸ hz.pc,fun r v k => hz.regs r v (cov.sub r v k)⟩,
    fun r hr => ?_⟩
  rw [fr r (fun mem => by
    have := List.all_eq_true.mp wr r mem
    rw [hr] at this
    cases this),keep r hr]

/-- Read a trace that ends with two result registers against a list of 64-bit registers:
the results sit above every listed register, and the listed registers are outside `W`. -/
theorem Trace.abs {W : ℕ → Bool} {γ : SymRegs} {a b pc' x y : ℕ}
    (r : Trace P t R M N W s pc' [(a,x),(b,y)]) (hx : x < 2^64) (hy : y < 2^64)
    (hγ : ∀ e ∈ γ, W e.1 = false) (hs : Abs s pc γ) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z pc' ((a,UInt64.ofNat x)::(b,UInt64.ofNat y)::γ) := by
  obtain ⟨z,lane,hz,keep⟩ := r
  refine ⟨z,lane,hz.fault,hz.pc,fun r v k => ?_⟩
  unfold look at k
  cases e : Nat.beq a r <;> rw [e] at k
  · unfold look at k
    cases e' : Nat.beq b r <;> rw [e'] at k
    · obtain ⟨c,hc',rfl⟩ := look_mem k
      rw [keep _ (hγ c hc')]
      exact hs.2.2 _ _ k
    · obtain rfl := Nat.eq_of_beq_eq_true e'
      cases k
      rw [toNat_ofNat_lt hy]
      exact hz.regs b y (by unfold word; rw [e]; unfold word; rw [e']; rfl)
  · obtain rfl := Nat.eq_of_beq_eq_true e
    cases k
    rw [toNat_ofNat_lt hx]
    exact hz.regs a x (by unfold word; rw [e]; rfl)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance
