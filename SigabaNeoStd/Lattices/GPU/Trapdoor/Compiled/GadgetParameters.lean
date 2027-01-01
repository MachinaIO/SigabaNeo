import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRadixBounds
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTrial

/-!
# Extra, lift and positional parameters of the compiled scalar reader
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric
open White.Candidate (bucketOf prefixOf)
open White.Offer (lead)
open Scalar

set_option exponentiation.threshold 512

open RadixTrace (weight Bounded)
open Profile (G)

variable {b n : ℕ} (pr : Radix 2013265921 b n (G b) 0)

def extra (b : ℕ) : Params :=
  ⟨(gadgetHalf b).log2,gLog b,0,1,1,1⟩

def lift (b n : ℕ) (v : ZMod 2013265921) : Params :=
  ⟨(liftHalf b n).log2,gLog b,-(v.val:ℤ),2013265921,normAt b n,1⟩

def digit (b i : ℕ) (x : ℤ) : Params :=
  ⟨(digitHalf b).log2,gLog b,x * (b:ℤ)^(i+1),normAt b (i+1),normAt b (i+1),normAt b i⟩

private theorem log_bound {h : ℕ} (pow : ∃ k, h = 2^k) (le : h ≤ 2^34) :
    h.log2 ≤ 34 ∧ h = 2^h.log2 := by
  obtain ⟨k,rfl⟩ := pow
  rw [Nat.log2_eq_log_two,Nat.log_pow (by decide)]
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le,rfl⟩

theorem extra_matches (hb : 2 ≤ b) :
    Matches (extra b) (Source.extra b) := by
  have top := Nat.pow_le_pow_right (by decide : 0 < 2) (gLog_le b)
  have L := log_bound ⟨_,gadgetHalf_eq b⟩ ((Nat.div_le_self _ _).trans top)
  exact ⟨⟨L.1,gLog_le b,by simp [center,extra],⟨Nat.one_pos,show 1 < 2^63 by decide⟩,
    ⟨Nat.one_pos,show 1 < 2^63 by decide⟩,⟨Nat.one_pos,show 1 < 2^63 by decide⟩⟩,L.2,Gates.extra_ready hb⟩

theorem lift_le (N fuel j h : ℕ) : liftGo N fuel j h ≤ h := by
  induction fuel generalizing j h with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [liftGo]
    split
    · exact le_rfl
    · exact (ih _ _).trans (Nat.div_le_self _ _)

theorem lift_matches (v : ZMod 2013265921) :
    Matches (lift b n v) (Source.lift pr v) := by
  have L := log_bound (liftHalf_pow pr) ((lift_le _ _ _ _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (gLog_le b)))
  refine ⟨⟨L.1,gLog_le b,?_,⟨Nat.succ_pos _,show 2013265921 < 2^63 by decide⟩,
    ⟨normAt_pos _ _,normAt_lt pr.base pr.minimal⟩,⟨Nat.one_pos,show 1 < 2^63 by decide⟩⟩,L.2,
    Gates.lift_ready pr v⟩
  have := v.val_lt
  change |-(v.val:ℤ) / 2013265921| ≤ 2^40
  rw [abs_le]
  omega

theorem digit_matches (i : ℕ) (hi : i < n) (x : ℤ) (hx : Bounded b (i+1) x) :
    Matches (digit b i x) (Source.digit b i x pr.base (weight pr i hi)) := by
  have d := normAt_lt pr.base (weight pr i hi)
  have L : (digitHalf b).log2 ≤ 34 ∧ digitHalf b = 2^(digitHalf b).log2 := by
    unfold digitHalf
    split <;> decide
  refine ⟨⟨L.1,gLog_le b,?_,⟨normAt_pos _ _,d⟩,⟨normAt_pos _ _,d⟩,?_⟩,
    L.2,Gates.digit_ready pr hi x hx⟩
  · change |x * (b:ℤ)^(i+1) / (normAt b (i+1):ℤ)| ≤ 2^40
    rw [← floor_center,abs_le]
    have small := abs_le.mp (digit_ratio b i x hx)
    constructor
    · apply Int.le_floor.mpr
      push_cast
      push_cast at small
      linarith
    · apply Int.floor_le_iff.mpr
      push_cast
      push_cast at small
      linarith
  · have small := normAt_lt pr.base
      ((Nat.pow_le_pow_right (by have := pr.base; omega : 0 < b) (Nat.le_succ i)).trans_lt (weight pr i hi))
    exact ⟨normAt_pos _ _,small⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial
