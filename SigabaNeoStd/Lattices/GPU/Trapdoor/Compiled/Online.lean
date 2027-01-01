import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCircuit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Preimage

/-!
# The online sampler on an accepted proposal

The initial launch uses the accepted proposal, cached product and fresh
tape. Its status, signed rows and digit residues pass to the correction
launches for the selected number of primes.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Online
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Profile
open Gadget.Entry (Params)

noncomputable section

def Executes (p : Params) (t : Secret p.width) (out : Correction.Output p.width) : Prop :=
  ∃ W : WriteSet, (∀ l, W l → Gadget.writable p l) ∧
    Maximum.Executes (Gadget.Entry.machine p) W (fun y =>
      Correction.Correct p.base p.width p.draw p.work p.out t out
        (Gadget.Entry.machine p).init y.mem)

variable {p : Params} {pub : Public p.width} {t : Secret p.width} {x : Generated.Coordinates p.width}
  {u : Target} {a : Gadget.Values} {f : Compiled.Tape}

theorem run (gen : Generated p.base pub t) (h : Gadget.Ready p f a)
    (o : Gadget.Operands p.base a pub u x)
    (hp : Finish.Proposal p.draw (Gadget.Entry.machine p).init x) :
    Executes p t (Layout.encode (Run.finish gen u x (Gadget.RadixTrace.online p.base p.width f))) := by
  obtain ⟨W,wr,go⟩ := Gadget.answer gen h o
  exact ⟨W,wr,go.map fun _ ans => Correction.correction ⟨hp,ans⟩⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Online
