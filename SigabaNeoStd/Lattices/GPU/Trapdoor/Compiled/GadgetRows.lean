import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryInput

/-!
# Shared row layout for digit writes, failure clearing and the output loop
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Row
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params Id coeff rows degree Active)

variable {p : Params} {t : Id p} {n i : ℕ}

/-- Number of gadget rows. -/
def count := 31

/-- Index in `out->x` of the word of row `d` of the coefficient of the lane. -/
def word (t : Id p) (d : ℕ) := rows+coeff t+1024*d

/-- Bytes of `out->x` up to the end of the last gadget row. -/
def span := 8*(rows+1024*count)

theorem word_fits (a : Active t) (hi : i < count) (hn : span ≤ n) : 8*word t i+8 ≤ n := by
  unfold Active degree at a
  unfold word rows
  unfold span rows count at hn
  unfold count at hi
  omega

/-- Two active lanes share a byte of their rows only when they serve the same
coefficient and the same row. -/
theorem word_unique {s t : Id p} {a b : ℕ} {l : Loc} (hs : Active s) (ht : Active t)
    (fs : p.out.field 8 (word s a) l)
    (ft : p.out.field 8 (word t b) l) : coeff s = coeff t ∧ a = b := by
  have e : word s a = word t b := Buffer.unique fs ft
  unfold Active degree at hs ht
  unfold word at e
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Row
