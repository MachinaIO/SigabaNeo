import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCandidateDigit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReadTape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTrace
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Lift

/-!
# Specialization of the per-coefficient reader to the decoded profile
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream Geometric
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
open Read (attempts)

theorem depth : Nat.clog 2 2013265921 = 31 := by decide
theorem lift_width : liftHalf 2 30 = 8 := by decide
theorem gadget_width : gadgetHalf 2 = 8 := by decide

theorem step : columnStep 2 30 = 1 := by
  rw [columnStep,gadget_width,lift_width]
  rfl

theorem length : columnWords 2 31 = attempts := by
  rw [columnWords,depth,show 31-1 = 30 by rfl,step]
  rfl

/-- The compiled parameters give a minimum-width column. No redundant
digits precede the lift. -/
theorem radix : Radix 2013265921 2 30 (G 2) 0 :=
  (widths (w := 31) (by decide : 2 ≤ 2) (by decide)).prefixRadix

theorem weight (i : ℕ) (hi : i < 30) : 2^(i+1) < 2013265921 :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans_lt radix.minimal

noncomputable def liftSlot (v : ZMod 2013265921) :=
  slot (Source.lift radix v) (lift_scale radix) (Double.PTX.lift_supported radix v)
    (le_max_right (stepWords (gadgetHalf 2)) _)

noncomputable def digitSlot (i : ℕ) (hi : i < 30) (x : ℤ) :=
  slot (Source.digit 2 i x radix.base (weight i hi)) (digit_scale radix i hi)
    (Double.PTX.digit_supported radix hi x) (digitStep_le 2 30)

theorem lift_words (v : ZMod 2013265921) : (liftSlot v).words = 1 := by
  change stepWords (liftHalf 2 30) = 1
  rw [lift_width]
  rfl

theorem digit_words (i : ℕ) (hi : i < 30) (x : ℤ) :
    (digitSlot i hi x).words = 1 := by
  change stepWords (digitHalf 2) = 1
  rw [Candidate.digit_half]
  rfl

/-- The contiguous section of the input tape used by this launch. -/
noncomputable def online (f : Tape) : Run.Online 2 31 :=
  Layout.online 2 31 (f.window 0 (Layout.onlineWords 2 31))

/-- The words inspected by coefficient `i` are one row apart in memory. -/
def words (f : Tape) (i : ℕ) : Tape :=
  fun j => if j < attempts then f (j*1024+i) else 0

theorem start (f : Tape) (i : Fin 1024) :
    Sampling.cursor (words f i.val) 0 =
      Lanes.Cursor.ofTape (online f (Fintype.equivFin _ ((),i))) := by
  unfold online Lanes.Cursor.ofTape Sampling.cursor
  congr 1
  funext j
  by_cases hj : j < attempts
  · have hj' : j < columnWords 2 31 := by rw [length]; exact hj
    simp only [words,hj,hj',ite_true,dite_true,Layout.online_at,Tape.window,Nat.zero_add]
    exact congrArg f (by simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm])
  · have hj' : ¬j < columnWords 2 31 := by rw [length]; exact hj
    simp only [words,hj,hj',ite_false,dite_false]

theorem value (f : Tape) {p : Entry.Params} (t : Entry.Id p) (k : ℕ) :
    Read.value (fun j => (f j).val) t k =
      (words f (Entry.coeff t) (k+Entry.lane t)).val := by
  unfold Read.value Read.Valid Read.word Read.index words
  by_cases h : k+Entry.lane t < attempts <;> simp [h]

theorem read (pr : Profile 2013265921 2 31 (G 2) 0) (v : ZMod 2013265921)
    (f : Tape) (i : Fin 1024) :
    Lanes.read (gadgetScript pr v) (columnWords 2 31)
      (online f (Fintype.equivFin _ ((),i))) =
      (Sampling.cursor (words f i.val) 0).run (Gates.lifting radix v id) := by
  rw [Lanes.read_eq,← Lanes.Cursor.init,← start]
  let c := Sampling.cursor (words f i.val) 0
  change c.run (Gates.lifting radix
    (v-(2:ZMod 2013265921)^31 * (Digits.total 2 (0:ZV 0):ZMod 2013265921))
    (fun x => Fin.append x (0 : ZV 0))) = _
  have endMap : (fun x : ZV 31 => Fin.append x (0 : ZV 0)) = id := by
    funext x
    rw [Fin.append_right_nil _ _ rfl]
    rfl
  have zero : Digits.total 2 (0:ZV 0) = 0 := by simp [Digits.total]
  rw [endMap,zero,Int.cast_zero,mul_zero,sub_zero]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column
