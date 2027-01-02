import SigabaNeoStd.Circuit.Unsigned.Iterate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Mask
import SigabaNeoStd.Circuit.Unsigned.PublicDivision
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed
import SigabaNeoStd.Circuit.Unsigned.Barrel

/-!
# Fixed-point cutoff for undecided prefixes

The public denominator is shifted at circuit construction. A comparison
handles saturation before the 230 quotient bits. Each of the 224
squares takes the top half of one full product. Bucket selection only
routes the final result.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Word Context U64 NatWire)
open SigabaNeo.Fixed.Unsigned.PublicDivision (pairBits divide divide_eq)

variable {C : Context} {r : C.Input} {x d i : ℕ}


set_option exponentiation.threshold 1024
private theorem high {u : Word C (n+n)} {q m : ℕ}
    (he : u.bits r = pairBits n q m) (hq : q < 2^n) :
    ((u.slice n 256).bits r).toNat = q % 2^256 := by
  rw [slice_nat, he, pairBits, BitVec.toNat_append_eq_mul_add, Nat.add_comm,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (BitVec.isLt _),
    Nat.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]

def ratio (d : ℕ) (v : Word C 384) : Word C 256 :=
  (v.cat (.constant 224 0)).share (.constant 0 0) fun x _ ↦
    Word.choose (x.lt (.constant 608 (d*2^230))) ((divide d x 230).slice 608 256)
      (.constant 256 (64*2^224))

theorem ratio_eq {v : Word C 384} (hv : (v.bits r).toNat = x) (hd : 0 < d) (hu : d < 2^377) :
    ((ratio d v).bits r).toNat = Fixed.quotient x d := by
  have hm : d*2^230 < 2^608 := (Nat.mul_lt_mul_of_pos_right hu (by positivity)).trans (by decide)
  unfold ratio
  apply share_nat
  intro D s a _ he _
  rw [Word.bits_cat, BitVec.toNat_append_eq_mul_add, hv, Word.bits_constant, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.add_zero (x*2^224), Nat.mul_comm x] at he
  rw [Fixed.quotient_eq hd hu, Word.bits_choose, Word.test_lt, he, Word.bits_constant,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  have h : 2^224*x < d*2^230 ↔ 2^224*x / d < 64*2^224 := by
    rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm d]
    rfl
  split
  next e =>
    have hl := of_decide_eq_true e
    have hq := h.mp hl
    rw [min_eq_right hq.le, high (divide_eq a hd he hl) (hq.trans (by decide : 64*2^224 < 2^608)),
      Nat.mod_eq_of_lt (hq.trans (by decide : 64*2^224 < 2^256))]
  next e =>
    rw [min_eq_left (le_of_not_gt (mt h.mpr (by simpa using e))), Word.bits_constant,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]

def initial (v : Word C 256) : Word C 448 :=
  let a := (Word.constant 256 piUp).fullMul (v.add (.constant 256 1)) (by decide)
  (Word.constant 448 0).sub ((a.slice 224 448).add (.constant 448 1))

theorem initial_eq {v : Word C 256} (hv : (v.bits r).toNat = x) (hx : x < 64*2^224) :
    ((initial v).bits r).toNat = Fixed.initial x := by
  have hm : piUp * (x+1) / 2^224 < 2^232 := by
    refine (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_
    exact (Nat.mul_le_mul_left piUp hx).trans_lt (by decide)
  let a := (Word.constant 256 piUp).fullMul (v.add (.constant 256 1)) (by decide)
  have ha : (a.bits r).toNat = piUp * (x+1) := by
    rw [Word.bits_fullMul, Word.bits_constant, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide),
      Word.bits_add, BitVec.toNat_add, hv, Word.bits_constant, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 1 < 2^256), Nat.mod_eq_of_lt (by omega)]
  have hb : (((a.slice 224 448).add (.constant 448 1)).bits r).toNat =
      piUp * (x+1) / 2^224 + 1 := by
    rw [Word.bits_add, BitVec.toNat_add, slice_nat, ha,
      Nat.mod_eq_of_lt (hm.trans (by decide : 2^232 < 2^448)),
      Word.bits_constant, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2^448),
      Nat.mod_eq_of_lt (by omega)]
  rw [Fixed.initial_eq hx, initial, Word.bits_sub, BitVec.toNat_sub, hb, Word.bits_constant,
    BitVec.toNat_ofNat, Nat.zero_mod]
  omega

def squares (k : ℕ) (a : Word C 448) : Word C 448 :=
  a.iterate (.constant 0 0) k fun b _ ↦ (b.fullMul b (by decide)).slice 448 448

theorem squares_work (k : ℕ) (a : Word C 448) :
    (squares k a).net.schedule.count = a.net.schedule.count +
      k * (SigabaNeo.Fixed.Net.mul 448).schedule.count := by
  rw [squares,Word.iterate_work,Word.constant_work,Word.slice_work,Nat.zero_add]
  change a.net.schedule.count + k * (0 + (SigabaNeo.Fixed.Net.mul 448).schedule.count) = _
  rw [Nat.zero_add]

theorem squares_eq (k : ℕ) {v : Word C 448} (hv : (v.bits r).toNat = x) :
    ((squares k v).bits r).toNat = Fixed.square^[k] x := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [squares, Word.iterate_last, Function.iterate_succ_apply']
    unfold squares at ih
    apply share_nat
    intro D s y _ hy _
    rw [slice_nat, Word.bits_fullMul, hy, ih, Fixed.square, Fixed.slice_eq]

def finalBits (v : Word C 448) (bucket : U64 C) : Word C 192 :=
  v.share bucket fun a b ↦
    let top := (((NatWire.ofWord a).shlBy (NatWire.ofWord b) 15).shr 256).low 208
    top.share (.constant 0 0) fun w _ ↦
      Word.choose (w.lt (.constant 208 (2^192))) (w.slice 0 192) (.constant _ (2^192-1))

theorem finalBits_eq {v : Word C 448} {b : U64 C} (hv : (v.bits r).toNat = x)
    (hb : (b.bits r).toNat = i) (hi : i < 16) :
    ((finalBits v b).bits r).toNat = Fixed.pack x i := by
  have hx : x < 2^448 := hv ▸ (v.bits r).isLt
  have hs : x / 2^(256-i) < 2^208 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have he : x * 2^i / 2^256 = x / 2^(256-i) := by
    conv => lhs; rhs; rw [← Nat.pow_sub_mul_pow 2 (by omega : i ≤ 256)]
    exact Nat.mul_div_mul_right _ _ (by positivity)
  rw [Fixed.pack_eq hx hi, he, finalBits]
  apply share_nat
  intro D s a c ha hc
  have hc' : (NatWire.ofWord c).read s = i := by rw [NatWire.read_ofWord, hc, hb]
  apply share_nat
  intro E u w _ hw _
  rw [NatWire.bits_low, BitVec.toNat_ofNat, NatWire.read_shr,
    NatWire.read_shlBy (by rw [hc']; omega), hc', NatWire.read_ofWord, ha, hv, he,
    Nat.mod_eq_of_lt hs] at hw
  rw [Word.bits_choose, Word.test_lt, hw, Word.bits_constant, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide)]
  by_cases h : x / 2^(256-i) < 2^192
  · rw [ite_eq_left (decide_eq_true h), slice_nat, hw, pow_zero, Nat.div_one, Nat.mod_eq_of_lt h,
      min_eq_right (by omega)]
  · rw [ite_eq_right (by simpa using h), Word.bits_constant, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide), min_eq_left (by omega)]

def cutoff (v : Word C 256) (bucket : U64 C) : Word C 192 :=
  v.share bucket fun a b ↦ Word.choose (a.lt (.constant _ (64*2^224)))
    (finalBits (squares 224 (initial a)) b) (.constant _ 0)

theorem cutoff_eq {v : Word C 256} {b : U64 C} (hv : (v.bits r).toNat = x)
    (hb : (b.bits r).toNat = i) (hi : i < 16) :
    ((cutoff v b).bits r).toNat = Fixed.cutoff x i := by
  have hx : x < 2^256 := hv ▸ (v.bits r).isLt
  have hw : Fixed.word x 7 = x/2^224 :=
    Nat.mod_eq_of_lt (by change x / 2^224 < 2^32; omega)
  rw [cutoff, Fixed.cutoff, hw]
  apply share_nat
  intro D s a c ha hc
  rw [Word.bits_choose, Word.test_lt, ha, hv, Word.bits_constant, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide)]
  by_cases h : x < 64*2^224
  · rw [ite_eq_left (decide_eq_true h), ite_eq_right (by omega)]
    exact finalBits_eq (squares_eq 224 (initial_eq (ha.trans hv) h)) (hc.trans hb) hi
  · rw [ite_eq_right (by simpa using h), ite_eq_left (by omega), Word.bits_constant,
      BitVec.toNat_ofNat, Nat.zero_mod]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
