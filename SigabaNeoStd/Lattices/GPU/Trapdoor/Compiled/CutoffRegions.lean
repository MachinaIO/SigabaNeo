import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MacSite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.GPU.PTX.Block.Numbers

/-!
# The common relative listing of the inlined cutoff
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

/-- Relative register numbers in the reference listing. Every use verifies
the decoded instructions and branch destinations at the target site. -/
def body (i k : ℕ) : List PInstr :=
  ((white_kernel.body.drop (733+i)).take k).map (relative 650)

def Slice (c : Site) (C : List PInstr) (i k : ℕ) : Prop :=
  At c.base (body i k) C (c.entryPc+i) k

structure Gate (c : Site) (C : List PInstr) (i k test dest : ℕ) : Prop where
  alu : Slice c C i k
  jump : C[c.entryPc+i+k]? = some (some (c.base+test,true),.bra (c.entryPc+dest))

structure Regions (c : Site) (C : List PInstr) : Prop where
  input : Gate c C 0 39 92 1383
  arg0 : Gate c C 40 3 101 95
  arg1 : Gate c C 44 5 105 95
  arg2 : Gate c C 50 6 109 95
  arg3 : Gate c C 57 7 113 95
  arg4 : Gate c C 65 8 117 95
  arg5 : Gate c C 74 9 121 95
  arg6 : Slice c C 84 11
  mul0 : Gate c C 391 4 424 458
  mul1 : Gate c C 396 5 429 458
  mul2 : Gate c C 402 6 433 458
  mul3 : Gate c C 409 7 437 458
  mul4 : Gate c C 417 8 441 458
  mul5 : Gate c C 426 9 445 458
  mul6 : Gate c C 436 10 449 458
  mul7 : Slice c C 447 11
  initial : Slice c C 458 31
  overflow : Gate c C 1340 14 1323 1383
  pack : Slice c C 1355 28

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
