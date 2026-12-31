import SigabaNeoStd.Lattices.GPU.Trapdoor.Lifting
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read

/-!
# Word offsets shared by the proposal and refinement kernels

The two limbs of each operand use the same stride. It must hold both a
possibly split proposal and the eleven planes of a refinement. Offsets
are counted in the element type of the field that is about to be used.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WorkLayout
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Distance in 32-bit words between consecutive limbs of a workspace operand. -/
def pitch (base w : ℕ) := max (11*w) (Lifting.components base*(136+w)) * 1024

/-- The cached public product follows the 64-bit proposal words. -/
abbrev ap (w : ℕ) := 2*((136+w)*1024)

/-- Index of the first 128-bit image entry within the proposal. -/
abbrev imageIndex (w : ℕ) := (136+w)*512+256

abbrev drawStatus (w : ℕ) := 4*(imageIndex w+w*1024)

/-- The partial sums begin after four 32-bit arrays. Each sum occupies
two 64-bit words. The comparison coin follows all eleven planes. -/
abbrev coinIndex (base w : ℕ) := 2*(pitch base w+11*(4*w))

/-- The 352-bit accumulator follows three 64-bit words of the comparison coin. -/
abbrev sumIndex (base w : ℕ) := 2*coinIndex base w+6

variable {base w : ℕ}

theorem pitch_le (base : ℕ) (hw : w ≤ 60) : pitch base w ≤ 675840 := by
  unfold pitch Lifting.components
  split <;> omega

theorem planes_le (base w : ℕ) : w*11264 ≤ pitch base w := by
  unfold pitch
  have := le_max_left (11*w) (Lifting.components base*(136+w))
  omega

theorem components_le (base w : ℕ) : Lifting.components base*(136+w)*1024 ≤ pitch base w :=
  Nat.mul_le_mul_right _ (le_max_right _ _)

theorem proposal_le (base w : ℕ) : (136+w)*1024 ≤ pitch base w := by
  have h := components_le base w
  unfold Lifting.components at h
  split at h <;> omega

theorem image_eq (w : ℕ) : ap w + 1024 = 4*imageIndex w := by unfold ap imageIndex; omega

theorem index_lt {y : ℕ} (t : Threads (4*w) y) : index t < w*1024 := by
  have hw : 0 < 4*w := by
    by_contra h
    have ht := t.1.isLt
    have hzero : 4*w*y*1 = 0 := by rw [show 4*w = 0 by omega, zero_mul, zero_mul]
    omega
  have := index_bound hw t
  omega

theorem index_limit {y : ℕ} (hw : w ≤ 60) (t : Threads (4*w) y) : index t < 61440 := by
  have := index_lt t
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WorkLayout
