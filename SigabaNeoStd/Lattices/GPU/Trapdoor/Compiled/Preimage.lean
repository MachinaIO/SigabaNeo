import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Reply
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Law

/-!
# Final PTX launch and preimage circuit

For each accepted proposal, the input conditions describe the state left by
the online digit, transform and multiplication kernels. This theorem starts
at that state. The PTX output is compared directly with the circuit port.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Gates SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {b w : ℕ} {pub : Public w} {key : Secret w}
  {draw work out : Buffer} {heap : List Alloc} {f : Data}

def coins (b w : ℕ) (r : BitVec (preimageSample b w).circuit.coins) :=
  Layout.sample b w (Layout.words (Layout.sampleWords b w)
    (tapeBytes (r.cast (preimageSample_coins b w)).toFin))

theorem onTape (h : Generated b pub key) (u : Target)
    (r : BitVec (preimageSample b w).circuit.coins) :
    readOutputBits (((preimageSample b w).circuit.run
      (preimageInput (some (pub,key)) u) r).get .here).data =
      Layout.encode (Run.samplePre h u (coins b w r)) := by
  rw [← preimageSample_correct h u r]
  exact readOutputBits_eq _

theorem preimage (hb : b = 2) (hw : w = 31)
    (h : Generated b pub key) (u : Target) (r : BitVec (preimageSample b w).circuit.coins)
    {p : Generated.Coordinates w} (hp : Run.perturb h (coins b w r).1 = some p)
    (ok : Input draw work out heap f)
    (hr : Ready key p (Run.onlineDigits h u p (coins b w r).2) out
      (machine draw work out heap).init f) :
    ∃ d, decodeEntry finishArt = some d ∧ ∃ s,
      Result ((launch draw work out heap).prog d) s ∧ Matches out s.mem
        (readOutputBits (((preimageSample b w).circuit.run
          (preimageInput (some (pub,key)) u) r).get .here).data) := by
  refine ⟨_,finish_ptx_decoded,?_⟩
  have hc : Recovery.corrections b w = 1 := by rw [hb,hw]; decide
  rw [onTape h,Run.samplePre,hp]
  exact reply hw hc ok hr

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish
