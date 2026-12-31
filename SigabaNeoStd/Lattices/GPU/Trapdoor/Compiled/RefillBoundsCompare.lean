import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBoundsUpper
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSites

/-!
# Instructions 933 to 946 of decision_refill_kernel

The leader compares the eight words of the lower endpoint with the eight words of the
constant 256, both read back from its local frame, from the top word down. Register 785
counts the words that remain. A lower endpoint below 256 falls through to instruction 947
and any other value lands on 963.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}
  {N m : Mem} {s : Thread} {x d : ℕ} {r : Rest} {c : Wide} {R : WriteSet}

/-- The comparison loop against the constant 256 in either shape. -/
def start (σ : Shape) : Lex.Site := ⟨σ.pc 933,σ.reg 785,8,false,σ.pc 963,4,5⟩

theorem start_code (σ : Shape) (base w : ℕ) : Lex.Gate (start σ) (σ.kernel base w).body := by
  cases σ <;> exact ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

/-- Both arrays of the frame are readable as the operands of the comparison. -/
theorem arrays (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (hR : ∀ l, Stack.both l → R l) :
    Lex.Arrays (start σ) ((σ.machine base w key draw work k heap).env headLane)
      R (Stack.image x 256 m) x 256 1572864 1572896 := by
  refine ⟨by cases σ <;> decide,by cases σ <;> decide,?_,?_⟩
  · intro j hj
    change j < 8 at hj
    simpa only [Stack.words,ite_eq_left hj] using
      Stack.load (m := m) (x := x) (y := 256) σ base w key draw work k heap hR
        (show j < 16 by omega)
  · intro j hj
    change j < 8 at hj
    have h := Stack.load (m := m) (x := x) (y := 256) σ base w key draw work k heap hR
      (show 8+j < 16 by omega)
    rw [Stack.words,ite_eq_right (by omega),show 8+j-8 = j by omega,
      show 1572864+4*(8+j) = 1572896+4*j by omega] at h
    exact h

/-- A register found in a list of registers below `b` is below `b`. -/
theorem below {ρ : SymRegs} {b j : ℕ} {v : UInt64}
    (small : ρ.all (fun p => p.1 < b)) (found : look ρ j = some v) : j < b := by
  induction ρ with
  | nil => simp [look] at found
  | cons p tail ih =>
    rcases p with ⟨a,w⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at small
    by_cases e : a = j
    · exact e ▸ small.1
    · apply ih small.2
      simpa [look,e] using found

/-- Instructions 933 to 946 compare the lower endpoint with 256 through the leader's
local arrays. A value below 256 reaches 947 and any other value reaches 963. -/
theorem compareRun (hR : ∀ l, Stack.both l → R l) (hx : x < 2^256)
    (hs : Abs s (σ.pc 933) (summed σ x d r c)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) headLane R (Stack.image x 256 m) N s z
        blank ∧
      Abs z (if x < 256 then σ.pc 947 else σ.pc 963) (summed σ x d r c) := by
  have hc : ((σ.machine base w key draw work k heap).env headLane).code =
      (σ.kernel base w).body := rfl
  obtain ⟨z,p,f⟩ := (start_code σ base w).run (N := N) hc
    (arrays (m := m) σ base w key draw work k heap hR) hx (by cases σ <;> decide) hs.1 hs.2.1
    (hs.2.2 4 1572864 (by cases σ <;> rfl)) (hs.2.2 5 1572896 (by cases σ <;> rfl))
  have small : (summed σ x d r c).all (fun p => p.1 < σ.reg 785) = true := by cases σ <;> rfl
  have line : z.pc = if x < 256 then σ.pc 947 else σ.pc 963 := by
    rw [p.line]
    cases σ <;> rfl
  refine ⟨z,p.path,p.safe,line,?_⟩
  intro a v h
  rw [f a (below (b := σ.reg 785) small h)]
  exact hs.2.2 a v h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
