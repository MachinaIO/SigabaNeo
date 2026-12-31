import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetContext
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetUpdate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitStore
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftResult

/-!
# The paths between sampling rounds of gadget_kernel

`GadgetStream::sample` in `cuda/gaussian.cuh` lifts a residue, then draws one digit per
position from the top down. Each accepted digit is stored to its gadget row and subtracted
from the running value. The value left at position zero is stored to row zero.

The theorems here join the lift result, the digit store and the remainder update on the
register contexts of `Context`.

* `lift`: instructions 2494 to 2509 pass an accepted lift draw to the top of the digit loop.
* `missing`: a failed digit draw leaves for instruction 5019 with the failure flag set.
* `next`: a digit accepted above position zero is stored and the lane returns to the top of
  the digit loop.
* `last`: the digit accepted at position zero and the final value are stored and the lane
  arrives at instruction 5019 with the failure flag clear.

Every lane reads no memory. Only the lane leader writes.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Return
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.Trapdoor.MP12
open SigabaNeo.Lattices.GPU.Trapdoor.Geometric (normAt)
open LiftFix (lo hi)
open Distance.Trace (push)
open Entry (Params Id machine launch coeff lane rows Active)
open Reciprocal (carried)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {p : Params} {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread}
  {i k n : ℕ} {x j : ℤ} {v : ZMod 2013265921}

/-! ## Shared setup -/

/-- A state that holds a register list holds every list that the first one covers. -/
theorem weaken {pc : ℕ} {ρ σ : SymRegs} (hs : Abs s pc ρ) (h : Live ρ σ) : Abs s pc σ :=
  hs.sub h.sub

/-- The lane flag of register 4461: zero on the lane leader and one on the other lanes. -/
def flag (t : Id p) : ℕ := if lane t = 0 then 0 else 1

/-- The registers that survive a round lie outside the remainder update. -/
theorem saved_untouched : ∀ e ∈ Context.saved t k, Update.touched e.1 = false := by
  simp [Context.saved,carried,Context.fixed,Context.destination,Entry.initial,Update.touched,
    Update.written]

/-- The registers that survive a round lie outside the block after the lift. -/
theorem lifted_unwritten : ∀ e ∈ Context.lifted t v j k, LiftResult.written e.1 = false := by
  simp [Context.lifted,Context.saved,carried,Context.fixed,Context.destination,Entry.initial,
    LiftResult.written]

/-- After the store of an accepted digit, the registers of the remainder update lie above
the ones that survive the round. -/
theorem stored_update (t : Id p) (i : ℕ) (x j : ℤ) (k : ℕ) :
    Live (DigitStore.stored t i (u (ofInt 64 j)) (Context.accepted t i x j k))
      (push (Update.before x j i (normAt 2 i) (flag t)) (Context.saved t k)) := by
  unfold DigitStore.stored flag
  by_cases h : lane t = 0
  · rw [ite_eq_left h,ite_eq_left h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,trivial⟩
  · rw [ite_eq_right h,ite_eq_right h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,trivial⟩

/-- Instructions 4961 to 4973 on an accepted digit: the lane arrives at the remainder
update, and the lane leader has stored the digit to its row. -/
theorem store (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (a : Active t) (hn : Row.span ≤ n) (hi : i < 30) (hj : |j| ≤ 1024)
    (mem : lane t = 0 → p.out.initialized N 8 (Row.word t (i+1)) (ofInt 64 j))
    (hs : Abs s 4961 (Context.accepted t i x j k)) :
    ∃ z, Lane (machine p) t R M N s z (DigitStore.target t i) ∧
      Abs z 4974 (push (Update.before x j i (normAt 2 i) (flag t)) (Context.saved t k)) := by
  obtain ⟨lower,upper⟩ := abs_le.mp hj
  obtain ⟨z,run,hz,-⟩ := DigitStore.save (R := R) (M := M) fit admit a hn hi lower upper
    rfl rfl rfl rfl rfl mem hs
  exact ⟨z,run,weaken hz (stored_update t i x j k)⟩

/-! ## The lift -/

/-- Instructions 2494 to 2509 after a lift draw `j` of magnitude at most 129: the lane
arrives at the top of the digit loop at position 30 with the lift target as its value. -/
theorem lift (hj : |j| ≤ 129) (hs : Abs s 2494 (Context.lifted t v j k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z 2510 (Context.loop t 30 (Radix.liftTarget v j) k) := by
  obtain ⟨z,run,hz⟩ := LiftResult.run (R := R) (M := M) (N := N) (Entry.code t)
    lifted_unwritten rfl rfl hj hs
  exact ⟨z,run,weaken hz ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,trivial⟩⟩

/-! ## A failed draw -/

/-- Instructions 4961 to 4967 after a failed digit draw: the lane leaves for instruction
5019 with the failure flag set and writes no memory. -/
theorem missing (hs : Abs s 4961 (Context.missing t)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 5019 (Context.complete t 0 1) := by
  obtain ⟨z,run,hz,-⟩ := DigitStore.missing (t := t) (R := R) (M := M) (N := N) rfl rfl hs
  exact ⟨z,run,weaken hz ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

/-! ## A digit above position zero -/

/-- Instructions 4961 to 4995 on a digit `j` accepted at position `i+1` with `0 < i`: the
lane leader stores the digit to row `i+1`, and every lane returns to the top of the digit
loop at position `i` with the updated value. -/
theorem next (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (a : Active t) (hn : Row.span ≤ n) (pos : 0 < i) (hi : i < 30) (hj : |j| ≤ 1024)
    (mem : lane t = 0 → p.out.initialized N 8 (Row.word t (i+1)) (ofInt 64 j))
    (hs : Abs s 4961 (Context.accepted t i x j k)) :
    ∃ z, Lane (machine p) t R M N s z (DigitStore.target t i) ∧
      Abs z 2510 (Context.loop t i (Digits.remaining 2 i x j) k) := by
  obtain ⟨lower,upper⟩ := abs_le.mp hj
  obtain ⟨b,first,hb⟩ := store (R := R) (M := M) fit admit a hn hi hj mem hs
  obtain ⟨z,rest,hz⟩ := Update.loop (R := blank) (M := M) (N := N) (Entry.code t) pos hi
    (j := j) (by omega) (Update.normAt_lt (by omega))
    (show flag t < 2^64 by unfold flag; split <;> decide) saved_untouched hb
  have both := first.follow rest (fun _ h => h.elim) (fun _ _ h => h)
  simp only [blank,or_false] at both
  exact ⟨z,both,weaken hz ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,trivial⟩⟩

/-! ## The digit at position zero -/

/-- The bytes that a lane writes at position zero: rows 1 and 0 on the lane leader and
nothing on the other lanes. -/
def final (t : Id p) : WriteSet :=
  if lane t = 0 then fun l => p.out.field 8 (Row.word t 1) l ∨ p.out.field 8 (Row.word t 0) l
  else blank

theorem final_leader (h : lane t = 0) :
    final t = fun l => p.out.field 8 (Row.word t 1) l ∨ p.out.field 8 (Row.word t 0) l :=
  ite_eq_left h

theorem final_other (h : lane t ≠ 0) : final t = blank := ite_eq_right h

/-- Instructions 4961 to 5018 on a digit `j` accepted at position 1 whose final value lies
within 1024 of zero: the lane leader stores the digit to row 1 and the final value to row 0,
and every lane arrives at instruction 5019 with the failure flag clear. -/
theorem last (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (a : Active t) (hn : Row.span ≤ n) (hj : |j| ≤ 1024)
    (hy : |Digits.remaining 2 0 x j| ≤ 1024)
    (mem : lane t = 0 → p.out.initialized N 8 (Row.word t 1) (ofInt 64 j))
    (value : lane t = 0 →
      p.out.initialized N 8 (Row.word t 0) (ofInt 64 (Digits.remaining 2 0 x j)))
    (hs : Abs s 4961 (Context.accepted t 0 x j k)) :
    ∃ z, Lane (machine p) t R M N s z (final t) ∧ Abs z 5019 (Context.complete t 0 0) := by
  obtain ⟨lower,upper⟩ := abs_le.mp hj
  obtain ⟨b,first,hb⟩ := store (R := R) (M := M) fit admit a hn (by decide) hj mem hs
  by_cases h : lane t = 0
  · rw [DigitStore.target_leader h] at first
    rw [show flag t = 0 from ite_eq_left h] at hb
    rw [final_leader h]
    obtain ⟨c,second,hc⟩ := Update.leader (R := blank) (M := M) (N := N) (Entry.code t)
      (j := j) (by omega) (Update.normAt_lt (by decide)) hy saved_untouched hb
    obtain ⟨z,third,hz,-⟩ := DigitStore.last (R := blank) (M := M) fit admit a hn rfl rfl
      (value h) hc
    exact ⟨z,first.follow (second.before third) (fun _ h => h.elim) (fun _ _ h => h),
      weaken hz ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  · rw [DigitStore.target_other h] at first
    rw [show flag t = 1 from ite_eq_right h] at hb
    rw [final_other h]
    obtain ⟨z,second,hz⟩ := Update.follower (R := R) (M := M) (N := N) (Entry.code t)
      (j := j) (by omega) (Update.normAt_lt (by decide)) hy saved_untouched hb
    exact ⟨z,first.before second,weaken hz ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Return
