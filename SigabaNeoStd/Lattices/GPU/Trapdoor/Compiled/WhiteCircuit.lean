import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteAnswer
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Collect

/-!
# Agreement of the compiled white sampler with the shared subcircuit

The statement is pointwise for the supplied bytes and includes tape
exhaustion. Drawing those bytes uniformly gives the same option law
as independent batches of the finite sampler.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open Entry (Params)
open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream
open SigabaNeo.Fixed.Unsigned (Context)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

set_option synthInstance.maxSize 2048

variable {p : Params} {pub : Public p.width} {t : Secret p.width} {C : Context}
  {r : C.Input}

noncomputable def draw (gen : Generated p.base pub t) (v : ByteArray) :=
  Run.white gen (tapes p.base p.width (inputWords v))

/-- The launch of the kernel at the radix and width of `p` and the shared
subcircuit compute the same option from the same bytes. -/
theorem correct (gen : Generated p.base pub t) {v : ByteArray} (h : Ready p (inputWords v))
    {a : Gates.Feed C (((136+p.width)*8)*Layout.warpWords p.base)}
    (ha : Gates.Reads r a (Layout.words (((136+p.width)*8)*Layout.warpWords p.base) v)) :
    (∃ W : WriteSet, (∀ l, W l → writable p l) ∧
      Maximum.Executes (Entry.machine p) W (Reply p (draw gen v))) ∧
    Gates.Represents r (Gates.whiteArray p.base p.width a) (Gates.rowBits finSumFinEquiv)
      (draw gen v) := by
  refine ⟨answer gen h,?_⟩
  rw [draw,tapes_bytes]
  exact Gates.whiteArray_eq gen ha

/-- The fixture at radix 2 and width 31 decodes to the program of that profile. -/
theorem decoded (hb : p.base = 2) (hw : p.width = 31) :
    decodeEntry whiteArt = some (kernel p.base p.width) := by
  rw [hb,hw,binary]
  exact white_ptx_decoded

theorem distribution (gen : Generated p.base pub t) :
    (uniformCoinBytes (8*Entry.tapeWords p)).map (draw gen) = whiteLaw p.width gen.base := by
  have size : Entry.tapeWords p = ((136+p.width)*8)*Layout.warpWords p.base := by
    rw [stride gen.base]
    rfl
  rw [← Run.white_law gen,size]
  have eq : draw gen = Run.white gen ∘ Layout.rows ((136+p.width)*8) (Layout.warp p.base) ∘
      Layout.words (((136+p.width)*8)*Layout.warpWords p.base) := by
    funext v
    simp only [draw,tapes_bytes,Function.comp_apply]
  rw [eq]
  exact Layout.bytes _ _

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
