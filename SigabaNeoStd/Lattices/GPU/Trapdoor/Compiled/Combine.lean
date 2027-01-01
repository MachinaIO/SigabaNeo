import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Remainder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeCombine
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Public

/-!
# Recombining the split public product on the device

Every profile launches four blocks of 256 threads. Each one combines
the NTT elements at i and 1024+i and writes one 32-bit result.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Combine
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem next {i : ℕ} (h : i < 1024) : low32 (u i + 1024) = u (i+1024) := by
  change low32 (u i + u 1024) = _
  rw [← UInt64.ofNat_add, low32_ofNat (by omega)]

abbrev Id := Threads 4 1
abbrev Values := ℕ → ZMod 2013265921

def launch (src dst : Buffer) (heap : List Alloc) := grid 4 1 [src.addr,dst.addr] heap
def writes (dst : Buffer) (t : Id) := dst.field 4 (index t)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Combine
