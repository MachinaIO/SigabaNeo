import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Nearest
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Operands
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Recovery
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetHint

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Estimate
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-! The magnitude follows the two separately rounded binary64 operations.
The sign is retained for conversion toward negative infinity. -/
open Compiled.Gadget Double Gates.Binary
open Lachesis.Float PtxSym.Block.Scalar.IntOp
set_option exponentiation.threshold 2400

variable {C : Context} {r : C.Input} {p : Plan} {s : Stage p} {v : Value C} {x : ℝ}

def product (m : Word C 128) (f : ℕ) : Value C :=
  RoundEven.out ((ofWord (splitValue false m)).mul (lit (publicScaled (Double.PTX.cvt 64 f)))) (2^576)

def quotient (m : Word C 128) (f d : ℕ) : Value C :=
  RoundEven.out ((ofWord (product m f)).shl 576) (publicScaled (Double.PTX.splitWord .rm d))

theorem quotient_eq {m : Word C 128} (h : s.Valid) (hm : (m.bits r).toNat = s.magnitude) :
    ∃ z, Represents (decide (s.center < 0)) s.approx z ∧
      Has r (quotient m s.factor s.divisor) z := by
  obtain ⟨a,f,fa⟩ := Hint.cast h.factor_lt
  have range := (Double.PTX.Span.split s.magnitude_lt).1.prod fa
  obtain ⟨b,w,hb,near⟩ := Hint.product s.signed_rep f range
  have hw : Has r (product m s.factor) b := by
    apply RoundEven.correct (by positivity) _ (range.range (by decide) (by decide)) near
    have e := (splitValue_eq hm).1
    rw [read_mul,read_ofWord,read_lit,Nat.cast_mul,e,
      (publicScaled_eq f (fa.range (by decide) (by decide))).1,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have pos : 0 < Double.split down s.divisor :=
    (mul_pos (show (0:ℝ) < s.divisor by exact_mod_cast h.divisor_range.1)
      (by norm_num : (0:ℝ) < 1-3/2^52)).trans_le (split_bounds s.divisor).lower.1
  have d := (Double.PTX.splitWord_eq h.divisor_range.2).1
  have hd := (Double.PTX.Span.split h.divisor_range.2).1
  obtain ⟨_,bd,z,hz,e⟩ := Hint.divide w d hb hd pos
  refine ⟨z,hz,?_⟩
  have dv := (publicScaled_eq d (hd.range (by decide) (by decide))).1
  have dp : 0 < publicScaled (Double.PTX.splitWord .rm s.divisor) := by
    exact_mod_cast (by rw [dv]; positivity :
      (0:ℝ) < publicScaled (Double.PTX.splitWord .rm s.divisor))
  apply RoundEven.correct dp _ bd e
  rw [read_shl,read_ofWord,Nat.cast_mul,hw,Nat.cast_pow,Nat.cast_ofNat,dv,
    mul_div_mul_right _ _ (by positivity),mul_div_right_comm]

def reject (a : Value C) : Flag C := (Word.constant 1152 (2^55*2^576)).lt a

private theorem below {w : ℕ} {u : Bool} (h : Represents u w x) :
    (Lachesis.AluOp.fsetp ⟨true,false,false,false⟩ f64 false 1).apply [w,0xc360000000000000] =
      PtxSym.Block.Scalar.IntOp.bit (decide ((if u then -x else x) < -(2:ℝ)^55)) := by
  have lo : Represents true 0xc360000000000000 (2^55) :=
    ⟨2^52,3,by decide +kernel,by norm_num⟩
  rw [Double.PTX.signedPredicate h lo]
  let y := if u then -x else x
  change (if Rel.holds _ (some (compare y (-(2:ℝ)^55))) then 1 else 0) = _
  change _ = PtxSym.Block.Scalar.IntOp.bit (decide (y < -(2:ℝ)^55))
  rcases lt_trichotomy y (-(2:ℝ)^55) with a|a|a
  · simp [compare_lt_iff_lt.mpr a,Rel.holds,PtxSym.Block.Scalar.IntOp.bit,a]
  · simp [a,Rel.holds,PtxSym.Block.Scalar.IntOp.bit]
  · simp [compare_gt_iff_gt.mpr a,Rel.holds,PtxSym.Block.Scalar.IntOp.bit,not_lt.mpr a.le]

private theorem above {w : ℕ} {u : Bool} (h : Represents u w x) :
    Double.PTX.gt w 0x4360000000000000 =
      PtxSym.Block.Scalar.IntOp.bit (decide ((2:ℝ)^55 < (if u then -x else x))) := by
  have hi : Represents false 0x4360000000000000 (2^55) :=
    ⟨2^52,3,by decide +kernel,by norm_num⟩
  rw [Double.PTX.gt,Double.PTX.signedPredicate h hi]
  let y := if u then -x else x
  change (if Rel.holds _ (some (compare y ((2:ℝ)^55))) then 1 else 0) = _
  change _ = PtxSym.Block.Scalar.IntOp.bit (decide ((2:ℝ)^55 < y))
  rcases lt_trichotomy y ((2:ℝ)^55) with a|a|a
  · simp [compare_lt_iff_lt.mpr a,Rel.holds,PtxSym.Block.Scalar.IntOp.bit,not_lt.mpr a.le]
  · simp [a,Rel.holds,PtxSym.Block.Scalar.IntOp.bit]
  · simp [compare_gt_iff_gt.mpr a,Rel.holds,PtxSym.Block.Scalar.IntOp.bit,a]

private theorem outside_iff (h : Represents (decide (s.center < 0)) s.approx x)
    (hx : 0 ≤ x) : s.outside = true ↔ (2:ℝ)^55 < x := by
  rw [Stage.outside,below h,above h,either_eq,taken_bit,Bool.or_eq_true]
  simp only [decide_eq_true_eq]
  split <;> constructor
  all_goals intro t
  all_goals first | (rcases t with t|t <;> linarith) | (left;linarith) | (right;linarith)

theorem reject_eq (h : Represents (decide (s.center < 0)) s.approx x) (hv : Has r v x) :
    (reject v).test r = s.outside := by
  have t : Has r (Word.constant 1152 (2^55*2^576)) (2^55) := by
    rw [Has,Word.bits_constant,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide)]
    norm_num
  rw [reject,Bool.eq_iff_iff,t.lt hv,outside_iff h hv.nonneg]

def floor64 (sign : Flag C) (v : Value C) : NatWire C :=
  let a := IntWire.lift (ofWord v)
  ((IntWire.mux sign a.neg a).div (2^576)).unsigned 64

theorem floor64_eq {q : Flag C} (h : Represents (decide (s.center < 0)) s.approx x)
    (hv : Has r v x) (hq : q.test r = decide (s.center < 0)) (ok : ¬ s.outside) :
    (floor64 q v).read r = s.guess := by
  have lo := hv.nonneg
  have hi := not_lt.mp (mt (outside_iff h lo).mpr ok)
  let y := if decide (s.center < 0) then -x else x
  have hr : -(2:ℤ)^63 ≤ ⌊y⌋ ∧ ⌊y⌋ < 2^63 := by
    rw [Int.le_floor,Int.floor_lt]
    push_cast
    unfold y
    split <;> constructor <;> linarith
  change _ = (f64.ex false s.approx).signed64 .rm
  rw [h.signed_floor hr,floor64,IntWire.read_unsigned,IntWire.read_div,IntWire.read_mux,
    IntWire.read_neg,IntWire.read_lift,read_ofWord,hq]
  have conv : ((↑(if decide (s.center < 0) then -((v.bits r).toNat:ℤ)
      else ((v.bits r).toNat:ℤ)):ℝ) / (↑(2^576:ℕ):ℝ)) = y := by
    unfold y
    split <;> push_cast <;> rw [hv] <;> ring
  have e := congrArg Int.floor conv
  rw [Int.floor_div_natCast,Int.floor_intCast] at e
  rw [e]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Estimate
