import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetSample
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRadixRead

/-!
# The stage of a column determines the next scalar draw

The early stages keep the weight and norm at their initial values.
The lift starts the signed accumulator. In the descending stages the
weight is a power of the radix and the norm loses its square.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open SigabaNeo.Lattices.Trapdoor.MP12 Geometric
open Entry (Params)
open Profile (G)

abbrev Config (p : Params) := Profile 2013265921 p.base p.width (G p.base) 0

variable {p : Params} {b i : ℕ} {v : ZMod 2013265921} {x : ℤ}

/-- Number of stages before and after the lift. -/
theorem count (h : Config p) :
    last p.base+1+extraCount p.base p.width = p.width := h.count

theorem prefix_size (h : Config p) :
    last p.base+1 = Nat.clog p.base 2013265921 := RadixTrace.prefix_count h

theorem scale_lt (b i : ℕ) : scaleAt b i < 2013265921 := Nat.mod_lt _ (by decide)

theorem limit_le (b : ℕ) : limit b ≤ 2^40 := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (gLog_le b)
  unfold limit
  omega

theorem norm_step (b i : ℕ) : normAt b (i+1) = normAt b i + b^(i+1)*b^(i+1) := by
  induction i with
  | zero => simp [normAt,Nat.add_comm]
  | succ i ih =>
    conv => lhs; rw [normAt,ih]
    conv => rhs; lhs; rw [normAt]
    rw [pow_succ b (i+1)]
    ring

namespace LoopState

def early (p : Params) (i : ℕ) (v : ZMod 2013265921) : LoopState :=
  ⟨i,p.base^last p.base,normAt p.base (last p.base),0,v,scaleAt p.base i⟩

def descending (p : Params) (i : ℕ) (x : ℤ) (v : ZMod 2013265921) : LoopState :=
  ⟨p.width-i,p.base^i,normAt p.base i,x,v,scaleAt p.base (extraCount p.base p.width)⟩

theorem position (h : Config p) (hi : i < last p.base) :
    extraCount p.base p.width < p.width-(i+1) := by
  have := count h
  omega

theorem extra (h : Config p) (hw : p.width ≤ 60) (hi : i < extraCount p.base p.width) :
    (early p i v).Ready p.base p.width (Trial.extra p.base) := by
  have ⟨valid,half',_⟩ := Trial.extra_matches h.base
  have e := count h
  refine ⟨hw,show i < p.width by omega,h.prefixRadix.minimal,
    normAt_lt h.base h.prefixRadix.minimal,scale_lt _ _,valid,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [numerator,early,hi,Trial.extra]
  · simp [divisor,early,hi,Trial.extra]
  · simp [first,early,hi,Trial.extra]
  · simp [second,early,not_lt.mpr hi.le,Trial.extra]
  · exact (ite_eq_left hi).trans half'
  · change |(0:ℤ)| < 2^127
    norm_num
  · simp [Trial.extra]

theorem lift (h : Config p) (hw : p.width ≤ 60) :
    (early p (extraCount p.base p.width) v).Ready p.base p.width
      (Trial.lift p.base (last p.base) v) := by
  have ⟨valid,half',_⟩ := Trial.lift_matches h.prefixRadix v
  have e := count h
  refine ⟨hw,show extraCount p.base p.width < p.width by omega,h.prefixRadix.minimal,
    normAt_lt h.base h.prefixRadix.minimal,scale_lt _ _,valid,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [numerator,early,Trial.lift]
  · simp [divisor,early,Trial.lift]
  · simp [first,early,Trial.lift,last]
  · simp [second,early,Trial.lift]
  · simpa only [half,early,lt_self_iff_false,ite_false,ite_true] using half'
  · have := v.val_lt
    change |-(v.val:ℤ)| < 2^127
    rw [abs_lt]
    omega
  · have small : (v.val : ℝ) < 2013265921 := by exact_mod_cast v.val_lt
    simp only [Trial.lift,Int.cast_neg,Int.cast_natCast,Nat.cast_ofNat,abs_div,abs_neg,
      Nat.abs_cast,abs_of_pos (by norm_num : (0:ℝ) < 2013265921)]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2013265921)]
    linarith

theorem digit (h : Config p) (hw : p.width ≤ 60) (hi : i < last p.base)
    (hx : RadixTrace.Bounded p.base (i+1) x) :
    (descending p (i+1) x v).Ready p.base p.width (Trial.digit p.base i x) := by
  have ⟨valid,half',_⟩ := Trial.digit_matches h.prefixRadix i hi x hx
  have top := RadixTrace.weight h.prefixRadix i hi
  have e := position h hi
  have size := count h
  refine ⟨hw,show p.width-(i+1) < p.width by omega,top,normAt_lt h.base top,scale_lt _ _,
    valid,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [numerator,descending,not_lt.mpr e.le,Ne.symm e.ne,Trial.digit]
  · simp [divisor,descending,not_lt.mpr e.le,Ne.symm e.ne,Trial.digit]
  · simp [first,descending,not_lt.mpr e.le,Trial.digit]
  · simp only [second,descending,e,ite_true,Trial.digit,norm_step,Nat.add_sub_cancel]
  · simpa only [half,descending,not_lt.mpr e.le,Ne.symm e.ne,ite_false] using half'
  · have mag := hx.product h.base top top
    rw [Nat.cast_pow] at mag
    exact mag.trans (by norm_num)
  exact digit_ratio _ _ _ hx

end LoopState

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
