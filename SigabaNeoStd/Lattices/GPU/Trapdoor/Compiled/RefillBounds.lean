import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBoundsCompare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBoundsLower

/-!
# Instructions 879 to 998 of decision_refill_kernel

After the contraction the leader holds the lower endpoint `x` in registers 20 down to 13
and in the first array of its local frame, and the contracted width `d` in registers 594
to 617. It computes the upper endpoint `x + d + 256`, writes the constant 256 into the
second array, compares the two arrays, and replaces the first seven words of the first
array by those of `x - 256`, saturated at zero. The eighth word is stored by instruction
1001 from register 795.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}
  {R : WriteSet} {x d : ℕ} {r : Rest} {c : Wide} {s : Thread} {m n : Mem}

/-- The bytes written before instruction 999: the constant and seven words of the result. -/
def touched (l : Loc) := Stack.right l ∨ Stack.low l

theorem touched_both {l : Loc} (h : touched l) : Stack.both l :=
  h.elim .inr (fun e => .inl (Stack.low_left e))

/-- Instructions 933 to 998 from a frame that already holds `x` and 256. -/
theorem reduce (hf : σ = .split → c.Fits (Decision.shift base) x)
    (hR : ∀ l, Stack.both l → R l) (hx : x < 2^256)
    (hs : Abs s (σ.pc 933) (summed σ x d r c)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) headLane R (Stack.image x 256 m)
        (Stack.image (x-256) 256 n) s z Stack.low ∧ Abs z (σ.pc 999) (bounded σ x d r c) := by
  obtain ⟨a,cmp,ha⟩ := compareRun (w := w) (key := key) (draw := draw) (work := work) (k := k)
    (heap := heap) (N := Stack.image (x-256) 256 n) (m := m) hR hx hs
  obtain ⟨z,sub,hz⟩ := lowerRun (w := w) (key := key) (draw := draw) (work := work) (k := k)
    (heap := heap) (M := Stack.image x 256 m) (m := n) hf ha
  exact ⟨z,cmp.before (Spec.inputs sub (fun _ e => e.elim)),hz⟩

/-- The leader runs instructions 879 to 998. Only the left input must be initialized.
The code reads only its two local arrays, writes
the second array and the first seven words of the first, and reaches 999 with the words
of `x + d + 256` and of `x - 256` in registers and every other live register unchanged. -/
theorem run (hf : σ = .split → c.Fits (Decision.shift base) x)
    (init : ∀ l, Stack.left l → m l = Stack.image x 256 m l) (hx : x < 2^256)
    (hs : Abs s (σ.pc 879) (incoming σ x d r c)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) headLane Stack.both m
        (Stack.image (x-256) 256 n) s z touched ∧ Abs z (σ.pc 999) (bounded σ x d r c) := by
  obtain ⟨a,add,ha⟩ := upper (w := w) (key := key) (draw := draw) (work := work) (k := k)
    (heap := heap) (M := m) (y := x) (m := m) hf hs
  obtain ⟨z,rest,hz⟩ := reduce (w := w) (key := key) (draw := draw) (work := work) (k := k)
    (heap := heap) (m := m) (n := n) (R := Stack.both) hf (fun _ => id) hx ha
  refine ⟨z,?_,hz⟩
  have all := Spec.seq add rest ?_ ?_
  · exact Spec.inputs all (fun _ e => e.elim (fun f => f.elim) id)
  · exact fun l e free => init l (e.resolve_right free)
  · intro l e _
    exact Stack.right_same x (x-256) 256 m n l e

/-- No byte outside the two arrays is written. -/
theorem run_private {l : Loc} (h : touched l) : ∃ i < 64, l = Stack.byte i := by
  rcases touched_both h with ⟨i,hi,j,hj,rfl⟩|⟨i,hi,j,hj,rfl⟩
  · exact ⟨_,by omega,rfl⟩
  · exact ⟨_,by omega,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
