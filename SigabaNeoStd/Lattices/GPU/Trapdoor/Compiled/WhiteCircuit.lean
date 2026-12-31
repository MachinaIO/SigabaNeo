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

variable {p : Params} {pub : Public 31} {t : Secret 31} {C : Context} {r : C.Input}

noncomputable def draw (gen : Generated 2 pub t) (v : ByteArray) :=
  Run.white gen (tapes (inputWords v))

theorem correct (gen : Generated 2 pub t) {v : ByteArray} (h : Ready p (inputWords v))
    {a : Gates.Feed C (((136+31)*8)*Layout.warpWords 2)}
    (ha : Gates.Reads r a (Layout.words (((136+31)*8)*Layout.warpWords 2) v)) :
    (∃ d, decodeEntry whiteArt = some d ∧ ∃ W : WriteSet,
      (∀ l, W l → writable p l) ∧
      Maximum.Executes ((Entry.launch p).prog d) W (Reply p (draw gen v))) ∧
    Gates.Represents r (Gates.whiteArray 2 31 a) (Gates.rowBits finSumFinEquiv)
      (draw gen v) := by
  refine ⟨⟨_,white_ptx_decoded,answer gen h⟩,?_⟩
  rw [draw,tapes_bytes]
  exact Gates.whiteArray_eq gen ha

theorem distribution (gen : Generated 2 pub t) :
    (uniformCoinBytes (8*Entry.tapeWords)).map (draw gen) = whiteLaw 31 gen.base := by
  have size : Entry.tapeWords = ((136+31)*8)*Layout.warpWords 2 := by
    rw [stride]
    rfl
  rw [← Run.white_law gen,size]
  have eq : draw gen = Run.white gen ∘ Layout.rows ((136+31)*8) (Layout.warp 2) ∘
      Layout.words (((136+31)*8)*Layout.warpWords 2) := by
    funext v
    simp only [draw,tapes_bytes,Function.comp_apply]
  rw [eq]
  exact Layout.bytes _ _

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
