import SigabaNeoStd.Circuit.Unsigned.Array

/-! Unsigned arithmetic and masks, with explicit wrapping and high products. -/
namespace SigabaNeo.Fixed.Unsigned
open Paper

variable {C : Context} {n : ℕ}

namespace Formula

/- Peel the high bits of both arguments together. The third register holds
the part of the result already written. Every digit needs a constant number
of term constructors. -/
private abbrev PairState := ℕ × ℕ × ℕ

private def strip (Γ : Scope) (k : ℕ) : Term Γ (PairState → PairState) :=
  let z : Term ((.i, PairState) :: Γ) PairState := .ref .i (by simp)
  let p := Term.nat (Γ:=((.i, PairState) :: Γ)) (2^k)
  let a := ge (.fst z) p
  let b := ge (.fst (.snd z)) p
  .family .i (.pair (.sub (.fst z) (.mul p a))
    (.pair (.sub (.fst (.snd z)) (.mul p b)) (.add (.snd (.snd z)) (.mul p (.mul a b)))))

private theorem digit (a k : ℕ) :
    (if 2^k ≤ a%2^(k+1) then 1 else 0) = (a.testBit k).toNat ∧
    a%2^(k+1) - 2^k * (a.testBit k).toNat = a%2^k := by
  have h := Nat.mod_lt a (Nat.two_pow_pos k)
  rw [Nat.mod_pow_succ,← Nat.toNat_testBit]
  cases a.testBit k <;> simp [h]

private theorem eval_strip {Γ : Scope} (ρ : Values Γ) (a b k : ℕ) :
    (strip Γ k).eval ρ (a%2^(k+1),b%2^(k+1),(a &&& b) - (a &&& b)%2^(k+1)) =
      (a%2^k,b%2^k,(a &&& b) - (a &&& b)%2^k) := by
  let x := a%2^(k+1)
  let y := b%2^(k+1)
  let p := Term.nat (Γ:=Γ) (2^k)
  let u := (ge (.nat x) p).eval ρ
  let v := (ge (.nat y) p).eval ρ
  change (x - 2^k*u, y - 2^k*v, ((a &&& b) - (a &&& b)%2^(k+1)) + 2^k*(u*v)) = _
  have hu : u = (a.testBit k).toNat := (eval_ge _ _ ρ).trans (digit a k).1
  have hv : v = (b.testBit k).toNat := (eval_ge _ _ ρ).trans (digit b k).1
  rw [hu,hv]
  refine Prod.ext (digit a k).2 (Prod.ext (digit b k).2 ?_)
  have e : (a &&& b)%2^(k+1) =
      (a &&& b)%2^k + 2^k*((a.testBit k).toNat*(b.testBit k).toNat) := by
    rw [Nat.mod_pow_succ,← Nat.toNat_testBit,Nat.testBit_and]
    cases a.testBit k <;> cases b.testBit k <;> rfl
  dsimp only
  have := Nat.mod_le (a &&& b) (2^(k+1))
  omega

private def andBits {Γ : Scope} (x y : Term Γ ℕ) : ℕ → ℕ → Term Γ PairState
  | _, 0 => .pair x (.pair y (.nat 0))
  | k, n+1 => .app (strip Γ k) (andBits x y (k+1) n)

private theorem eval_andBits {Γ : Scope} (x y : Term Γ ℕ) (ρ : Values Γ) (k n : ℕ)
    (hx : x.eval ρ < 2^(k+n)) (hy : y.eval ρ < 2^(k+n)) :
    (andBits x y k n).eval ρ =
      (x.eval ρ%2^k,y.eval ρ%2^k,(x.eval ρ &&& y.eval ρ) - (x.eval ρ &&& y.eval ρ)%2^k) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero] at hx hy
    simp only [andBits,Term.eval,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,
      Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left hx),Nat.sub_self]
  | succ n ih =>
    rw [show k+(n+1) = k+1+n by omega] at hx hy
    rw [andBits,Term.eval,ih _ hx hy,eval_strip]

def bitAnd {Γ : Scope} (w : ℕ) (x y : Term Γ ℕ) : Term Γ ℕ :=
  .snd (.snd (andBits x y 0 w))

theorem eval_bitAnd {Γ : Scope} (w : ℕ) (x y : Term Γ ℕ) (ρ : Values Γ)
    (hx : x.eval ρ < 2^w) (hy : y.eval ρ < 2^w) :
    (bitAnd w x y).eval ρ = x.eval ρ &&& y.eval ρ := by
  rw [bitAnd,Term.eval,Term.eval,eval_andBits _ _ _ _ _ (by simpa using hx) (by simpa using hy)]
  simp [Nat.mod_one]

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
