import SigabaNeoStd.Circuit.Unsigned.Array

/-! Unsigned arithmetic and masks, with explicit wrapping and high products. -/
namespace SigabaNeo.Fixed.Unsigned
open Paper

variable {C : Context} {n : ℕ}

namespace Formula

private def andBits {Γ : Scope} (w : ℕ) (x y : Term Γ ℕ) : ℕ → Term Γ ℕ
  | 0 => .nat 0
  | i+1 => .add (andBits w x y i) (.mul (.nat (2^i))
      (.mul (slice w i 1 x) (slice w i 1 y)))

private theorem eval_andBits {Γ : Scope} (w : ℕ) (x y : Term Γ ℕ) (ρ : Values Γ)
    (hx : x.eval ρ < 2^w) (hy : y.eval ρ < 2^w) (k : ℕ) :
    (andBits w x y k).eval ρ = (x.eval ρ &&& y.eval ρ) % 2^k := by
  induction k with
  | zero => simp [andBits, Term.eval, Nat.mod_one]
  | succ k ih =>
    rw [andBits, Term.eval, ih, Term.eval, Term.eval, Term.eval, eval_slice _ _ _ _ _ hx,
      eval_slice _ _ _ _ _ hy, Nat.mod_pow_succ (x := x.eval ρ &&& y.eval ρ) (k := k)]
    rw [pow_one, ← Nat.toNat_testBit, ← Nat.toNat_testBit, ← Nat.toNat_testBit, Nat.testBit_and]
    cases (x.eval ρ).testBit k <;> cases (y.eval ρ).testBit k <;> rfl

/-- Bind the operands once, independently of their bit width. -/
def bitAnd {Γ : Scope} (w : ℕ) (x y : Term Γ ℕ) : Term Γ ℕ :=
  let z : Term ((.i, ℕ × ℕ) :: Γ) (ℕ × ℕ) := .ref .i (by simp)
  .app (.family .i (andBits w (.fst z) (.snd z) w)) (.pair x y)

theorem eval_bitAnd {Γ : Scope} (w : ℕ) (x y : Term Γ ℕ) (ρ : Values Γ)
    (hx : x.eval ρ < 2^w) (hy : y.eval ρ < 2^w) :
    (bitAnd w x y).eval ρ = x.eval ρ &&& y.eval ρ := by
  let z : Term ((.i, ℕ × ℕ) :: Γ) (ℕ × ℕ) := .ref .i (by simp)
  exact (eval_andBits w (.fst z) (.snd z) ((x.eval ρ, y.eval ρ), ρ) hx hy w).trans
    (Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left hx))

end Formula

namespace Word

def bitAnd (a b : Word C n) : Word C n where
  net := .seq (.pair a.net b.net) (Net.bitAnd n)
  term := Formula.bitAnd n a.term b.term
  exact x := by
    rw [Net.eval, Net.eval, Net.bitAnd_spec, BitVec.toNat_and,
      Formula.eval_bitAnd _ _ _ _ (by rw [a.exact]; exact BitVec.isLt _)
        (by rw [b.exact]; exact BitVec.isLt _), a.exact, b.exact]

def shiftLeft (a : Word C n) (k : ℕ) : Word C n where
  net := .seq a.net (.shl k)
  term := .snd (Formula.divMod (.mul a.term (.nat (2^k))) n k)
  exact x := by
    rw [Net.eval, Net.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Term.eval, Formula.eval_divMod, Term.eval, Term.eval, a.exact]
    rw [Term.eval, Term.eval, a.exact, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (BitVec.isLt _) (by positivity)

def lit (x : UInt64) : U64 C := constant 64 x.toNat
def mul (a b : U64 C) : U64 C := (a.fullMul b (by decide)).slice 0 64
def high (a b : U64 C) : U64 C := (a.fullMul b (by decide)).slice 64 64
def shr (a : U64 C) (k : ℕ) : U64 C := a.slice k 64

@[simp] theorem value_lit (v : UInt64) (x : C.Input) : (lit v).value x = v := by
  apply UInt64.toBitVec_inj.mp
  change (constant 64 v.toNat).bits x = _
  rw [bits_constant, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

@[simp] theorem value_add (a b : U64 C) (x : C.Input) :
    (a.add b).value x = a.value x + b.value x := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_add]
  exact bits_add _ _ _

@[simp] theorem value_sub (a b : U64 C) (x : C.Input) :
    (a.sub b).value x = a.value x - b.value x := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_sub]
  exact bits_sub _ _ _

@[simp] theorem value_mul (a b : U64 C) (x : C.Input) :
    (a.mul b).value x = a.value x * b.value x := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul]
  change ((a.mul b).bits x).toNat = _
  rw [mul, bits_slice, BitVec.extractLsb'_toNat, bits_fullMul, Nat.shiftRight_zero]
  rfl

@[simp] theorem value_high (a b : U64 C) (x : C.Input) :
    (a.high b).value x = UInt64.ofNat ((a.value x).toNat * (b.value x).toNat / 2^64) := by
  apply UInt64.toNat_inj.mp
  change ((a.high b).bits x).toNat = _
  rw [high, bits_slice, BitVec.extractLsb'_toNat, bits_fullMul, Nat.shiftRight_eq_div_pow,
    UInt64.toNat_ofNat']
  rfl

@[simp] theorem value_bitAnd (a b : U64 C) (x : C.Input) :
    (a.bitAnd b).value x = a.value x &&& b.value x := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_and]
  exact Net.bitAnd_spec _ _

@[simp] theorem value_shiftLeft (a : U64 C) (k : ℕ) (x : C.Input) :
    (a.shiftLeft k).value x = UInt64.ofNat ((a.value x).toNat <<< k) := by
  apply UInt64.toNat_inj.mp
  change ((a.bits x) <<< k).toNat = _
  rw [BitVec.toNat_shiftLeft, UInt64.toNat_ofNat']
  rfl

@[simp] theorem value_shr (a : U64 C) (k : ℕ) (x : C.Input) :
    (a.shr k).value x = UInt64.ofNat ((a.value x).toNat >>> k) := by
  apply UInt64.toNat_inj.mp
  change ((a.shr k).bits x).toNat = _
  rw [shr, bits_slice, BitVec.extractLsb'_toNat, UInt64.toNat_ofNat']
  rfl

theorem value_lt (a b : U64 C) (x : C.Input) :
    (a.lt b).test x = decide ((a.value x).toNat < (b.value x).toNat) := test_lt _ _ _

theorem value_eq (a b : U64 C) (x : C.Input) :
    (a.eq b).test x = decide (a.value x = b.value x) := by
  rw [test_eq]
  simp only [← UInt64.toBitVec_inj]
  rfl

@[simp] theorem value_choose (f : Flag C) (a b : U64 C) (x : C.Input) :
    (choose f a b).value x = if f.test x then a.value x else b.value x := by
  rw [value, bits_choose]
  split <;> rfl

end Word
end SigabaNeo.Fixed.Unsigned
