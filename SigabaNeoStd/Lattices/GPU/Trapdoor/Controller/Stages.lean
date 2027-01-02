import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Proposal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Refine
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Online
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Effects

/-! # The native entries and the functional transition for each host request -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

/-- Refinements are one-based in the ABI. The index stored here is
zero-based so that even a single refinement uses round one. -/
inductive Stage (s : Shape) where
  | propose
  | refine (i : Fin s.sampling.refinements)
  | finish

namespace Stage

variable {s : Shape} {u : Buffers}

def calls (u : Buffers) : Stage s → List (Launch SampleOp)
  | .propose => Launch.propose s (u.addresses .sample)
  | .refine i => Launch.refineOnce s (u.addresses .sample) (i.val+1)
  | .finish => Launch.finish s (u.addresses .sample)

def value (u : Buffers) : Stage s → Bank → Bank
  | .propose => Sample.propose s u
  | .refine i => Sample.refineOnce s u (i.val+1)
  | .finish => Sample.online s u

theorem runs (h : Setup s .sample u) (q : Stage s) (B : Bank) :
    Runs u SampleOp.artifact (q.calls u) B (q.value u B) := by
  cases q with
  | propose => exact Sample.propose_run h B
  | refine i => exact Sample.refine_run h (Nat.succ_pos i.val) i.isLt B
  | finish => exact Sample.online_run h B

end Stage

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
