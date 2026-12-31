import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Assess
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Bind
import SigabaNeoStd.Lattices.GPU.Trapdoor.Center

/-!
# One scalar proposal on raw words

Bits 129 and 128 signal a suffix read and acceptance, respectively.
Rejections have a zero payload. A word without a bucket consumes no
suffix regardless of the unused comparison wires.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Geometric Double

variable {C : Context} {r : C.Input} {h : ℕ} {s c : ℝ} {x z : ℤ} {e : Shape} {f : Source s c h}

structure Ready (f : Source s c h) (e : Shape) (x : ℤ) : Prop where
  divisor : 0 < e.divisor
  bound : |x| < 2^127
  center : ⌊c⌋ = x / e.divisor
  argument : ∀ z, f.arg z = e.argument (z*e.divisor - x).natAbs
  fits : PTX.Supported f

def answer (t : Option ℤ × Bool) : BitVec 130 :=
  (BitVec.ofBool t.2 ++ BitVec.ofBool t.1.isSome) ++ BitVec.ofInt 128 (t.1.getD 0)

def emit (status : Word C 2) (v : Word C 128) : Word C 130 :=
  status.share v fun j y ↦ j.cat (Word.choose (isSet j 0) y (.constant 128 0))

theorem emit_eq {status : Word C 2} {v : Word C 128} {tie yes : Bool}
    (hj : status.bits r = BitVec.ofBool tie ++ BitVec.ofBool yes)
    (hv : v.bits r = BitVec.ofInt 128 z) :
    (emit status v).bits r = answer (if yes then some z else none, tie) := by
  unfold emit
  apply Word.share_eq
  intro D t j y he hy
  rw [Word.bits_cat, Word.bits_choose, isSet_eq, he, hj, hy, hv, Word.bits_constant,
    BitVec.testBit_toNat, BitVec.getLsbD_append, ite_eq_left (by decide : 0 < 1), BitVec.getLsbD_ofBool]
  cases yes <;> rfl

def judge (e : Shape) (x v : Word C 128) (a b : U64 C) (coin : Word C 192) : Word C 130 :=
  bind4 v x (a.cat b) coin fun y t u w ↦
    let dist := separation e.divisor t y (isSet (u.slice 64 64) 16)
    emit (assess e dist (u.slice 0 64) w) y

theorem judge_eq [NeZero h] (he : Ready f e x)
    {t v : Word C 128} {a b : U64 C} {coin : Word C 192} {w : ComparisonCoin}
    {i : Fin 16} {j : Fin h} {u : Word64}
    (ht : t.bits r = BitVec.ofInt 128 x) (hv : v.bits r = BitVec.ofInt 128 z)
    (ha : (a.bits r).toNat = u.val) (hb : (b.bits r).toNat = i.val)
    (hc : (coin.bits r).toNat = w.val) (hz : candidate ⌊c⌋ h i (u.val.testBit 16) j = z) :
    let q := (f.data z).test i.val (highBits w)
    let yes := q.getD (decide (w.val < resolve (f.arg z) i.val))
    (judge e t v a b coin).bits r = answer (if yes then some z else none, q.isNone) := by
  have hq := (candidate_eq _ _ _ _ _ _).mp hz
  have hl : offset ⌊c⌋ z / h < 16 := by
    rw [← hq.2, Nat.add_comm, Nat.add_mul_div_right _ _ (NeZero.pos h),
      Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    exact i.isLt
  have hf := he.fits z hl
  have hd : (z*e.divisor-x).natAbs < 2^128 := Shape.bound (he.argument z ▸ hf)
  unfold judge
  apply bind4_eq
  intro D s y t' p q hy ht' hp hq'
  have hm : (isSet (p.slice 64 64) 16).test s = decide (x / e.divisor < z) := by
    rw [isSet_eq, Word.bits_slice, hp, Word.bits_cat, BitVec.extractLsb'_append_eq_left,
      ha, hq.1, he.center]
  have hj : ((p.slice 0 64).bits s).toNat = i.val := by
    rw [Word.bits_slice, hp, Word.bits_cat, BitVec.extractLsb'_append_eq_right, hb]
  have dist := separation_eq he.divisor (ht'.trans ht) (hy.trans hv) hm hd
  exact emit_eq (assess_eq f z dist hj i.isLt ((congrArg BitVec.toNat hq').trans hc)
    (he.argument z) hf) (hy.trans hv)

def draw (h : ℕ) (e : Shape) (t : Word C 128) (a extra j k l : U64 C) : Word C 130 :=
  bind4 t (firstSet a 16) (a.cat extra) (proposalCoin a j k l) fun x b p w ↦
    let r := p.slice 64 64
    let v := proposal h (floorDiv e.divisor x) r (p.slice 0 64) b
    Word.choose (b.lt (.constant 64 16)) (judge e x v r b w) (.constant 130 0)

theorem draw_eq [NeZero h] (he : Ready f e x)
    {t : Word C 128} {a extra j k l : U64 C} {u v m n o : Word64}
    (ht : t.bits r = BitVec.ofInt 128 x)
    (ha : (a.bits r).toNat = u.val) (hv : (extra.bits r).toNat = v.val)
    (hj : (j.bits r).toNat = m.val) (hk : (k.bits r).toNat = n.val)
    (hl : (l.bits r).toNat = o.val) :
    (draw h e t a extra j k l).bits r = answer (wordStep f (u,v,m,n,o)) := by
  let d := decode h (u,v,m,n,o)
  change _ = answer (flagged f (d.1, d.2.1, d.2.2.1) d.2.2.2)
  rw [flagged]
  unfold draw
  apply bind4_eq
  intro D s y b p w hy hb hp hw
  have ha' : ((p.slice 64 64).bits s).toNat = u.val := by
    rw [Word.bits_slice, hp, Word.bits_cat, BitVec.extractLsb'_append_eq_left, ha]
  have hv' : ((p.slice 0 64).bits s).toNat = v.val := by
    rw [Word.bits_slice, hp, Word.bits_cat, BitVec.extractLsb'_append_eq_right, hv]
  have hc : (w.bits s).toNat = d.2.2.2.val :=
    (congrArg BitVec.toNat hw).trans (proposalCoin_eq (h := h) ha hj hk hl v)
  have hb' : (b.bits s).toNat = ((bucket d.1).map Fin.val).getD 16 :=
    (congrArg BitVec.toNat hb).trans (firstSet_eq ha)
  rw [Word.bits_choose, Word.test_lt, Word.bits_constant, BitVec.toNat_ofNat]
  dsimp only
  cases hq : bucket d.1 with
  | none =>
    rw [hq] at hb'
    rw [hb', ite_eq_right (by decide), Word.bits_constant]
    exact (by decide : (0#130) = answer (none, false))
  | some i =>
    rw [hq] at hb'
    change (b.bits s).toNat = i.val at hb'
    rw [hb', ite_eq_left (decide_eq_true i.isLt)]
    have hm : (floorDiv e.divisor y).bits s = BitVec.ofInt 128 ⌊c⌋ := by
      rw [he.center]
      exact floorDiv_eq he.divisor (hy.trans ht) he.bound
    exact judge_eq he (hy.trans ht) (proposal_eq f.power hm ha' hv' hb' m n o) ha' hb' hc
      (j := d.2.2.1) rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
