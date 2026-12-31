import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Result

/-!
# Signed widening, low products and finite reductions

All reductions here are over public dimensions. Signed arithmetic
is recorded modulo the width of its destination.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)

variable {C : Context} {r : C.Input} {m n k : ℕ}

def total (m : ℕ) : (n : ℕ) → (Fin n → Word C m) → Word C m
  | 0, _ => .constant m 0
  | n+1, f => (f 0).add (total m n (Fin.tail f))

theorem total_eq {f : Fin n → Word C m} {x : Fin n → ℤ}
    (hf : ∀ i, (f i).bits r = BitVec.ofInt m (x i)) :
    (total m n f).bits r = BitVec.ofInt m (∑ i, x i) := by
  induction n with
  | zero => rw [total, Word.bits_constant]; simp
  | succ n ih =>
    rw [total, Word.bits_add, Fin.sum_univ_succ, hf, BitVec.ofInt_add]
    exact congrArg _ (ih (x := fun i ↦ x i.succ) (fun i ↦ hf i.succ))

def largest : (n : ℕ) → (Fin n → U64 C) → U64 C
  | 0, _ => .constant 64 0
  | n+1, f => (f 0).share (largest n (Fin.tail f)) fun a b ↦ Word.choose (a.lt b) b a

theorem largest_eq {f : Fin n → U64 C} {x : Fin n → ℕ}
    (hf : ∀ i, ((f i).bits r).toNat = x i) :
    ((largest n f).bits r).toNat = Finset.univ.sup x := by
  induction n with
  | zero => rw [largest, Word.bits_constant]; simp
  | succ n ih =>
    rw [largest, Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
    apply share_nat
    intro D s u v hu hv
    have hh := ih (f := Fin.tail f) (x := fun i ↦ x i.succ) (fun i ↦ hf i.succ)
    rw [Word.bits_choose, Word.test_lt, hu, hv, hf, hh]
    change _ = max (x 0) (Finset.univ.sup (fun i : Fin n ↦ x i.succ))
    split
    · next h => rw [hv, hh, max_eq_right (of_decide_eq_true h).le]
    · next h => rw [hu, hf, max_eq_left (not_lt.mp (by simpa using h))]

def signExtend (a : Word C n) (m : ℕ) : Word C m :=
  let low := a.slice 0 m
  Word.choose (isSet a (n-1)) (low.sub (.constant m (2^n))) low

theorem widen_eq (a : Word C n) (m : ℕ) (r : C.Input) :
    (a.slice 0 m).bits r = BitVec.ofInt m ((a.bits r).toNat:ℤ) := by
  apply BitVec.eq_of_toNat_eq
  rw [slice_nat, pow_zero, Nat.div_one, BitVec.ofInt_natCast, BitVec.toNat_ofNat]

theorem signExtend_eq (a : Word C n) (m : ℕ) (r : C.Input) :
    (signExtend a m).bits r = BitVec.ofInt m (a.bits r).toInt := by
  rw [signExtend, Word.bits_choose, isSet_eq, BitVec.testBit_toNat,
    BitVec.toInt_eq_msb_cond, BitVec.msb_eq_getLsbD_last]
  split
  · rw [Word.bits_sub, widen_eq, Word.bits_constant, ofInt_sub, BitVec.ofInt_natCast _ (2^n)]
  · rw [widen_eq]

theorem signExtend64 {v : U64 C} {x : ℤ} (hv : v.bits r = BitVec.ofInt 64 x)
    (hx : |x| < 2^63) (m : ℕ) : (signExtend v m).bits r = BitVec.ofInt m x := by
  rw [signExtend_eq, hv, signed64 hx]

theorem slice_signed (x : ℤ) (h : k+m ≤ n) :
    (BitVec.ofInt n x).extractLsb' k m = BitVec.ofInt m (x/2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt,
    BitVec.toNat_ofInt]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_ediv, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  push_cast
  have hl : k ≤ n := by omega
  have he : (2:ℤ)^n = 2^k * 2^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hl]
  rw [Int.emod_def x, he, mul_assoc, Int.sub_mul_ediv_left _ _ (by positivity)]
  exact ((Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left
    (pow_dvd_pow (2:ℤ) (show m ≤ n-k by omega)) _)).sub_left _).eq.trans (by rw [sub_zero])

theorem timesLow_signed {a b : Word C n} {x y : ℤ} (hn : 0 < n)
    (ha : a.bits r = BitVec.ofInt n x) (hb : b.bits r = BitVec.ofInt n y) :
    (timesLow a b hn).bits r = BitVec.ofInt n (x*y) := by
  rw [timesLow_eq, ha, hb, BitVec.ofInt_mul]

theorem shift_signed {a : Word C n} {x : ℤ} (ha : a.bits r = BitVec.ofInt n x) (k : ℕ) :
    (a.shiftLeft k).bits r = BitVec.ofInt n (x*2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [shift_nat, ha, BitVec.ofInt_mul, BitVec.toNat_mul,
    ← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    Nat.mul_mod_mod]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
