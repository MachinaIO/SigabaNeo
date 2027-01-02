import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Key
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Streams
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Effects

/-! # Key readback from the complete native launch sequence -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

namespace Key

variable {s : Shape} {u : Buffers}

def report (s : Shape) (B : Bank) := keyResult s (B.burn s.keyWords)

def generate (s : Shape) (u : Buffers) (initial : Bank) (coins : Stream) :=
  let B := keyStart s initial coins
  report s (prepare s u (B.tape 0) B)

noncomputable def program (s : Shape) (u : Buffers) (initial : Bank) (coins : Stream) :=
  (launch u KeyOp.artifact (Launch.prepare s (u.addresses .key)) (keyStart s initial coins)).map
    (report s)

theorem correct (h : Setup s .key u) (initial : Bank) (coins : Stream) :
    Matches keyImages (program s u initial coins) (generate s u initial coins) := by
  let B := keyStart s initial coins
  exact ((run h (Bank.readTape B 0 _)).matches key_member).map (report s)

theorem positive (h : Setup s .key u) (initial : Bank) (coins : Stream) :
    0 < (program s u initial coins).count (fun _ => 1) := by
  rw [program,LaunchPlan.count_map]
  refine (run h (Bank.readTape (keyStart s initial coins) 0 _)).positive ?_
  exact List.cons_ne_nil _ _

end Key

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
