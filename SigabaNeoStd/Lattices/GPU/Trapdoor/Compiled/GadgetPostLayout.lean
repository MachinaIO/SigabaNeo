import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRows

/-!
# Per-coefficient memory layout of the output loop

The first residue uses the first limb of Work.b. The optional second
residue uses the second limb. The stride comes from the common work
layout, including the extra digits and the refinement planes.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params Id coeff degree Active)
open WorkLayout (pitch)

variable {p : Params} {t : Id p} {i j : ℕ}

def span (p : Params) := 4*(4*pitch p.base p.width)

def index (p : Params) (k i j : ℕ) := (2+j)*pitch p.base p.width+k+1024*i

abbrev residue (t : Id p) (i j : ℕ) := index p (coeff t) i j

def cells (t : Id p) (i : ℕ) : WriteSet :=
  fun l => ∃ j < Recovery.corrections p.base p.width, p.work.field 4 (residue t i j) l

def reads (t : Id p) (i : ℕ) : WriteSet :=
  fun l => p.out.field 8 (Row.word t i) l ∨ p.draw.field 8 (Row.word t i) l

def writes (t : Id p) (i : ℕ) : WriteSet :=
  fun l => cells t i l ∨ p.out.field 8 (Row.word t i) l

def source (t : Id p) : WriteSet := fun l => ∃ i < p.width, reads t i l

def both (t : Id p) : WriteSet := fun l => ∃ i < p.width, writes t i l

theorem count (b w : ℕ) : Recovery.corrections b w = 1 ∨ Recovery.corrections b w = 2 := by
  unfold Recovery.corrections
  split <;> simp

theorem fits (a : Active t) (hi : i < p.width) (hj : j < 2) :
    4*residue t i j+4 ≤ span p := by
  unfold Active degree at a
  have := WorkLayout.planes_le p.base p.width
  unfold residue index span
  interval_cases j <;> norm_num <;> omega

theorem unique {s : Id p} {a b r m : ℕ} {l : Loc} (hs : Active s) (ht : Active t)
    (ha : a < p.width) (hb : b < p.width) (hr : r < 2) (hm : m < 2)
    (fs : p.work.field 4 (residue s a r) l) (ft : p.work.field 4 (residue t b m) l) :
    coeff s = coeff t ∧ a = b ∧ r = m := by
  have e := Buffer.unique fs ft
  have := WorkLayout.planes_le p.base p.width
  unfold Active degree at hs ht
  unfold residue index at e
  interval_cases r <;> interval_cases m <;> norm_num at e ⊢ <;> omega

theorem same {s : Id p} {a b : ℕ} {l : Loc} (hs : Active s) (ht : Active t)
    (ha : a < p.width) (hb : b < p.width) (fs : cells s a l) (ft : cells t b l) :
    coeff s = coeff t ∧ a = b := by
  obtain ⟨r,hr,cr⟩ := fs
  obtain ⟨m,hm,cm⟩ := ft
  have := count p.base p.width
  obtain ⟨x,y,-⟩ := unique hs ht ha hb (by omega) (by omega) cr cm
  exact ⟨x,y⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
