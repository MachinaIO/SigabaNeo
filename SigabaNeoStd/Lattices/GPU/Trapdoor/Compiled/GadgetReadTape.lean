import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryInput

/-!
# Word addresses on a strided online tape

A complete prefix uses one or two words. The same read lemma applies to
each of the three words of a pending exact comparison.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params Id machine launch coeff lane Active)
open Geometric
open RadixTrace (words)

abbrev stop (p : Params) := columnWords p.base p.width

def prefixAt (p : Params) (q : Trial.Params) (f : Compiled.Tape) (i k l : ℕ) :=
  Trial.prefixAt q (words p.base p.width f i) (stop p) (k+l*q.step)

/-- The launch supplies the full allocation for the coefficient tapes. -/
structure Tape (p : Params) (f : Compiled.Tape) : Prop where
  admit : (launch p).Admits (kernel p.base p.width)
  source : p.coins.Fits p.heap (8*Layout.onlineWords p.base p.width)
  words : ∀ i < Layout.onlineWords p.base p.width,
    p.coins.initialized (machine p).init 8 i (f i).val

variable {p : Params} {f : Compiled.Tape} {t : Id p} {k : ℕ} {R : WriteSet}

theorem readWord (h : Tape p f) (a : Active t) (hk : k < stop p)
    (hr : ∀ i l, p.coins.field 8 i l → R l) :
    Load ((machine p).env t) R (machine p).init (.sp .global) 8
      (addPtr p.coins.addr (8*(k*1024+coeff t))).toNat
      (u (words p.base p.width f (coeff t) k).val).toNat := by
  have lt := RadixTrace.index_lt hk a
  rw [RadixTrace.words_at _ hk,toNat_ofNat_lt (Fin.isLt _)]
  exact Buffer.load h.source h.admit (Entry.globals (p := p)) (.inr rfl) (by omega)
    t (hr _) (h.words _ lt)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read
