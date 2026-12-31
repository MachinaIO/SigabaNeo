import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Mask

/-!
# Division by a public positive integer

Each step binds a quotient and a remainder, then consumes one
quotient bit. All shifts of the public divisor are static. Steps with
a divisor larger than the whole register disappear at construction.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Word Context)

variable {C : Context} {n d k x : ℕ} {r : C.Input}

def divide (d : ℕ) (a : Word C n) : ℕ → Word C (n+n)
  | 0 => (Word.constant n 0).cat a
  | k+1 =>
    if 2^n ≤ d then (Word.constant n 0).cat a else
    (divide (d*2) a k).share (.constant 0 0) fun v _ ↦
      let q := v.slice n n
      let z := v.slice 0 n
      let m := Word.constant n d
      let bit := z.lt m
      ((q.add q).add (Word.choose bit (.constant n 0) (.constant n 1))).cat
        (Word.choose bit z (z.sub m))

def pairBits (n q m : ℕ) := BitVec.ofNat n q ++ BitVec.ofNat n m

private theorem step_bits {v : Word C (n+n)} (hd : 0 < d) (hu : d < 2^n) (hx : x < 2^n)
    (he : v.bits r = pairBits n (x/(d*2)) (x%(d*2))) :
    let q := v.slice n n
    let z := v.slice 0 n
    let m := Word.constant n d
    let bit := z.lt m
    (((q.add q).add (Word.choose bit (.constant n 0) (.constant n 1))).cat
        (Word.choose bit z (z.sub m))).bits r = pairBits n (x/d) (x%d) := by
  have ht : x%(d*2) < 2^n := (Nat.mod_le _ _).trans_lt hx
  have eq := congrArg (fun a : ℕ × ℕ ↦ pairBits n a.1 a.2)
    (SigabaNeo.Fixed.Unsigned.Formula.half_step x d hd)
  refine Eq.trans ?_ eq
  dsimp only
  simp only [Word.bits_cat, Word.bits_add, Word.bits_choose, Word.test_lt, Word.bits_sub,
    Word.bits_constant, Word.bits_slice, he, pairBits, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht,
    Nat.mod_eq_of_lt hu, decide_eq_true_eq, two_mul, BitVec.ofNat_add]
  by_cases h : x%(d*2) < d
  · simp only [h, not_le.mpr h, ↓reduceIte, mul_zero, Nat.sub_zero]
  · simp only [h, not_lt.mp h, ↓reduceIte, mul_one]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu,
      show 2^n - d + x%(d*2) = x%(d*2) - d + 2^n by omega, Nat.add_mod_right]

theorem divide_eq (a : Word C n) (hd : 0 < d) (he : (a.bits r).toNat = x)
    (hx : x < d*2^k) : (divide d a k).bits r = pairBits n (x/d) (x%d) := by
  have hu : x < 2^n := he ▸ (a.bits r).isLt
  have zero (d : ℕ) (h : x < d) :
      ((Word.constant n 0).cat a).bits r = pairBits n (x/d) (x%d) := by
    rw [Word.bits_cat, Word.bits_constant, pairBits, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h,
      ← he, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  induction k generalizing d with
  | zero => exact zero d (by simpa using hx)
  | succ k ih =>
    rw [divide]
    split
    · exact zero d (by omega)
    · apply Word.share_eq
      intro D s v _ hv _
      have h := ih (d := d*2) (by omega) (by rwa [Nat.mul_assoc, ← pow_succ'])
      exact step_bits hd (by omega) hu (hv.trans h)

def quotient (d : ℕ) (a : Word C n) := (divide d a n).slice n n

theorem quotient_eq (a : Word C n) (hd : 0 < d) (r : C.Input) :
    ((quotient d a).bits r).toNat = (a.bits r).toNat / d := by
  have hx := (a.bits r).isLt
  have hu : (a.bits r).toNat < d*2^n :=
    hx.trans_le (Nat.le_mul_of_pos_left _ hd)
  rw [quotient, Word.bits_slice, divide_eq a hd rfl hu, pairBits,
    BitVec.extractLsb'_append_eq_left, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt hx)]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
