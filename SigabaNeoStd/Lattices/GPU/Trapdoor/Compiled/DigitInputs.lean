import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotInner
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff

/-!
# Inputs of init_digits_kernel and dot_kernel from the bytes left by earlier launches

The proposal image written by norm_v and the digit planes written by the
previous digit launch reach the next launch as bytes. The inputs below are
derived from the launch layout and that continuity of contents alone. No
hypothesis restates a computed value in the receiving memory.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery WorkLayout

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {base w : ℕ} {src prev draw work : Buffer} {M N K : Mem} {heap : List Alloc}
  {v : Gates.DigitVector w} {a : ℕ → Gates.DigitVector w} {bits : BitVec (264*(w*1024))}

/-- A signed two-word value follows a transfer of its sixteen bytes. -/
theorem Sum.available.feeds {n first offset i : ℕ} {x : ℤ}
    (feed : src.Feeds M draw N 8 (2*n) (2*first) (2*offset)) (hi : i < n)
    (read : Sum.available src M (first+i) x) : Sum.available draw N (offset+i) x := by
  obtain ⟨lo,up⟩ := read
  have l := feed.read (i := 2*i) (by omega)
    (by rw [show 2*first+2*i = 2*(first+i) by omega]; exact lo)
  have h := feed.read (i := 2*i+1) (by omega)
    (by rw [show 2*first+(2*i+1) = 2*(first+i)+1 by omega]; exact up)
  rw [show 2*offset+2*i = 2*(offset+i) by omega] at l
  rw [show 2*offset+(2*i+1) = 2*(offset+i)+1 by omega] at h
  exact ⟨l,h⟩

/-- The proposal image in launch order, extended by zero. -/
def Digits.imageOf (v : Gates.DigitVector w) (i : ℕ) : ℤ :=
  if h : i < w*1024 then v (Gates.cellOrder w ⟨i,h⟩) else 0

/-- The main residues of the digit planes in launch order, extended by zero. -/
def Digits.residuesOf (a : ℕ → Gates.DigitVector w) (i j : ℕ) : ZMod 2013265921 :=
  if h : i < w*1024 then (residue (a j (Gates.cellOrder w ⟨i,h⟩)) 2013265921 : ℕ) else 0

theorem Digits.imageOf_eq (v : Gates.DigitVector w) (i : Fin (w*1024)) :
    Digits.imageOf v i.val = v (Gates.cellOrder w i) := by
  rw [Digits.imageOf,dite_eq_left_of_eq_true (eq_true i.isLt)]

theorem Digits.residuesOf_val (fits : Planes.Fits a) (i : Fin (w*1024)) (j : ℕ) :
    (Digits.residuesOf a i.val j).val = residue (a j (Gates.cellOrder w i)) 2013265921 := by
  have small (x : ℤ) (hx : |x| ≤ 2^24) : residue x 2013265921 < 2013265921 := by
    have b := abs_le.mp hx
    unfold residue u32
    split <;> omega
  rw [Digits.residuesOf,dite_eq_left_of_eq_true (eq_true i.isLt),ZMod.val_natCast,
    Nat.mod_eq_of_lt (small _ (fits.plane j _))]

/-- The digit planes and their register follow a transfer of both residue arrays. -/
theorem Digits.Represents.feeds (h : Digits.Represents base prev K a bits)
    (feed : prev.Feeds K work N 4 (2*pitch base w) 0 0) : Digits.Represents base work N a bits := by
  refine ⟨h.fits,h.reg,fun i j hj => ?_⟩
  have lt := Digits.address_pitch base i.isLt hj
  obtain ⟨main,aux⟩ := h.arrays i j hj
  exact ⟨feed.atZero (by omega) main,feed.atZero (by omega) aux⟩

/-- The input of init_digits_kernel from the image that norm_v wrote. -/
theorem Digits.Init.received (hw : w ≤ 60)
    (admit : (Digits.Init.launch w draw work heap).Admits (Digits.Init.kernel base w))
    (source : draw.Fits heap (16*(imageIndex w+(w*1024)))) (target : work.Fits heap (4*(2*pitch base w)))
    (aligned : draw.addr % 16 = 0) (apart : draw.slot ≠ work.slot)
    (written : ∀ i : Fin (w*1024), Sum.available src M (imageIndex w+i.val) (v (Gates.cellOrder w i)))
    (feed : src.Feeds M draw (Digits.Init.machine base w draw work heap).init 8
      (2*(w*1024)) (2*imageIndex w) (2*imageIndex w)) :
    ∃ f, Digits.Init.Input base w draw work heap f ∧
      ∀ i : Fin (w*1024), f i.val = v (Gates.cellOrder w i) := by
  refine ⟨Digits.imageOf v,⟨hw,admit,source,target,aligned,apart,fun i hi => ?_⟩,
    Digits.imageOf_eq v⟩
  have sent := written ⟨i,hi⟩
  rw [← Digits.imageOf_eq v ⟨i,hi⟩] at sent
  have got := Sum.available.feeds feed hi sent
  unfold Sum.available at got
  rw [← Sum.word_lo,← Sum.word_hi] at got
  exact got

/-- The input of dot_kernel from the image that norm_v wrote and the digit
planes of the previous digit launch, with those planes in its initial memory. -/
theorem Sum.Dot.received (hw : w ≤ 60)
    (admit : (Sum.Dot.launch w draw work heap).Admits (Sum.Dot.kernel base w))
    (proposal : draw.Fits heap (16*(imageIndex w+(w*1024)))) (target : work.Fits heap (16*(pitch base w+44*w)))
    (aligned : draw.addr % 16 = 0) (apart : draw.slot ≠ work.slot)
    (written : ∀ i : Fin (w*1024), Sum.available src M (imageIndex w+i.val) (v (Gates.cellOrder w i)))
    (feed : src.Feeds M draw (Sum.Dot.machine base w draw work heap).init 8
      (2*(w*1024)) (2*imageIndex w) (2*imageIndex w))
    (planes : Digits.Represents base prev K a bits)
    (digits : prev.Feeds K work (Sum.Dot.machine base w draw work heap).init 4 (2*pitch base w) 0 0) :
    ∃ f, Sum.Dot.Input base w draw work heap f ∧
      (∀ i : Fin (w*1024), f.image i.val = v (Gates.cellOrder w i)) ∧
      Digits.Represents base work (Sum.Dot.machine base w draw work heap).init a bits := by
  have moved := planes.feeds digits
  refine ⟨⟨Digits.imageOf v,Digits.residuesOf a⟩,
    ⟨hw,admit,proposal,target,aligned,apart,fun i hi => ?_,fun i hi j hj => ?_⟩,
    Digits.imageOf_eq v,moved⟩
  · have sent := written ⟨i,hi⟩
    rw [← Digits.imageOf_eq v ⟨i,hi⟩] at sent
    exact Sum.available.feeds feed hi sent
  · have e := Digits.residuesOf_val planes.fits ⟨i,hi⟩ j
    dsimp only at e ⊢
    rw [e]
    exact (moved.arrays ⟨i,hi⟩ j hj).1

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
