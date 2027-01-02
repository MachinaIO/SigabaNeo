import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Compare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Cutoff
import SigabaNeoStd.Lattices.GPU.Trapdoor.Reader

/-!
# Scalar comparison for each Gaussian source

All scale factors and the divisor are public. The same distance
drives the directed binary64 calculation and the exact cutoff.
A tie both selects the latter and requests three suffix words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

set_option exponentiation.threshold 512

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Geometric Double

variable {C : Context} {r : C.Input} {h i x : ℕ} {s c : ℝ} {z : ℤ}

inductive Shape where
  | white (k : ℕ)
  | gadget (divisor a b k : ℕ)

def Shape.divisor : Shape → ℕ
  | .white _ => 1
  | .gadget d _ _ _ => d

def Shape.argument (e : Shape) (v : ℕ) : Argument :=
  match e with
  | .white k => .white v (2^k)
  | .gadget _ a b k => .gadget v a b (2^k)

def Shape.operands (e : Shape) (v : Word C 192) : Binary.Pair C :=
  match e with
  | .white k => Binary.white (v.slice 0 64) k
  | .gadget _ a b k => Binary.gadget v a b k

variable {e : Shape} {v : Word C 192} {b : U64 C} {a : Word C 192}

theorem Shape.bound (hf : PTX.Fits (e.argument x)) : x < 2^192 := by
  cases e
  · exact hf.1.trans (by decide)
  · exact hf.1

theorem Shape.operands_eq (hv : (v.bits r).toNat = x) (hf : PTX.Fits (e.argument x)) :
    let d := (e.argument x).data
    Binary.Tracks r (e.operands v) (d.lo,d.hi) := by
  cases e with
  | white k =>
    rcases hf with ⟨hx,l,hl,he⟩
    have hk : k = l := Nat.pow_right_injective (by decide : 2 ≤ 2) he
    apply Binary.white_eq _ (show k ≤ 64 by omega)
    rw [slice_nat, hv, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx]
  | gadget d l m k =>
    rcases hf with ⟨_,⟨hl,hu⟩,⟨hm,hw⟩,j,hj,he⟩
    have hk : k = j := Nat.pow_right_injective (by decide : 2 ≤ 2) he
    exact Binary.gadget_eq hv (show k ≤ 64 by omega)
      ⟨hl,hu⟩ ⟨hm,hw⟩

def Shape.exactCut (e : Shape) (v : Word C 192) (b : U64 C) : Word C 192 :=
  cutoff (ratio (e.argument 0).denominator (v.fullMul v (by decide))) b

theorem Shape.exactCut_eq (hv : (v.bits r).toNat = x) (hb : (b.bits r).toNat = i)
    (hi : i < 16) (hd : 0 < (e.argument x).denominator ∧ (e.argument x).denominator ≤ 2^326) :
    ((e.exactCut v b).bits r).toNat = resolve (e.argument x) i := by
  have h1 : (e.argument 0).denominator = (e.argument x).denominator := by cases e <;> rfl
  have h2 : (e.argument x).numerator = x*x := by cases e <;> rfl
  have hn : ((v.fullMul v (by decide)).bits r).toNat = (e.argument x).numerator % 2^384 := by
    have hl : x*x < 2^384 := by
      have h : x < 2^192 := hv ▸ (v.bits r).isLt
      exact (Nat.mul_le_mul_right x h.le).trans_lt (Nat.mul_lt_mul_of_pos_left h (by positivity))
    rw [h2, Nat.mod_eq_of_lt hl, Word.bits_fullMul, hv]
  rw [Shape.exactCut, h1]
  exact cutoff_eq (ratio_eq hn hd.1 (hd.2.trans_lt (by decide))) hb hi

def flagWord (f : Flag C) : Word C 1 := Word.choose f (.constant 1 1) (.constant 1 0)

theorem flagWord_eq (f : Flag C) (r : C.Input) :
    (flagWord f).bits r = BitVec.ofBool (f.test r) := by
  rw [flagWord, Word.bits_choose, Word.bits_constant, Word.bits_constant]
  cases f.test r <;> rfl

def reply (fast : Word C 2) (coin cut : Word C 192) : Word C 2 :=
  fast.share (flagWord (coin.lt cut)) fun j k ↦
    let tie := j.eq (.constant 2 2)
    (flagWord tie).cat (Word.choose tie k (j.slice 0 1))

theorem reply_eq {fast : Word C 2} {coin cut : Word C 192} {q : Option Bool} {u t : ℕ}
    (hf : fast.bits r = Binary.code q) (hc : (coin.bits r).toNat = u)
    (ht : (cut.bits r).toNat = t) :
    (reply fast coin cut).bits r =
      BitVec.ofBool q.isNone ++ BitVec.ofBool (q.getD (decide (u < t))) := by
  unfold reply
  apply Word.share_eq
  intro D y j k hj hk
  rw [flagWord_eq, Word.test_lt, hc, ht] at hk
  rw [Word.bits_cat, flagWord_eq, Word.bits_choose, Word.test_eq, hj, hf,
    Word.bits_constant, hk, Word.bits_slice, hj, hf]
  cases q with
  | none => rfl
  | some q => cases q <;> rfl

def assess (e : Shape) (v : Word C 192) (b : U64 C) (a : Word C 192) : Word C 2 :=
  v.shareThree b a fun y j u ↦
    reply (Binary.compare (e.operands y) j (u.slice 166 26)) u (e.exactCut y j)

theorem assess_eq (f : Source s c h) (z : ℤ) {coin : ComparisonCoin}
    (hv : (v.bits r).toNat = x) (hb : (b.bits r).toNat = i) (hi : i < 16)
    (ha : (a.bits r).toNat = coin.val) (he : f.arg z = e.argument x)
    (hf : PTX.Fits (f.arg z)) :
    let q := (f.data z).test i (highBits coin)
    (assess e v b a).bits r = BitVec.ofBool q.isNone ++
      BitVec.ofBool (q.getD (decide (coin.val < resolve (f.arg z) i))) := by
  unfold assess
  apply Word.shareThree_eq
  intro D w y j u hy hj hu
  have hy' := (congrArg BitVec.toNat hy).trans hv
  have hj' := (congrArg BitVec.toNat hj).trans hb
  have hu' := (congrArg BitVec.toNat hu).trans ha
  have hd := f.denom z
  rw [he] at hd hf
  refine reply_eq ?_ hu' ?_
  · apply Binary.source_eq f z _ hj' hi
    · rw [slice_nat, hu']
      exact Nat.mod_eq_of_lt (highBits coin).isLt
    · unfold Source.data
      rw [he]
      exact Shape.operands_eq hy' hf
  · rw [he]
    exact Shape.exactCut_eq hy' hj' hi hd

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
