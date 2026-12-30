import SigabaNeoStd.GPU.PTX.Coop.Memory
import SigabaNeoStd.GPU.PTX.Coop.Site
import SigabaNeoStd.GPU.PTX.Coop.Run
import SigabaNeoStd.Lattices.GPU.Run.Switching.Code

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Machine facts shared by all four phases. Every block has its own
16896-byte array, and all blocks address the same global scratch. -/

structure Device {m : Mode} (p : Param m) (P : Machine (GridId p)) (x : Data)
    (L : Layout m) : Prop where
  codeEq : ∀ t, (P.env t).code = code m
  window : ∀ t, (P.env t).window = 0
  geometry : Geometry P
  space : ∀ c i, P.space (sharedLoc "smem" c i) = .shared
  start : ∀ t, Abs (P.env t).start 0 (initialRegs p t)
  view : ∀ t, View (P.env t) P.init L p.params (x.views p) p.sizes
  heap : ∀ t, Coop.Heap (P.env t) P.init L p.scratch
  array : ∀ t, Shared (P.env t) "smem" t.1.val 1024 16896
  input : ∀ i, ptxHeapBase ≤ L.inAddrs i ∧ L.inAddrs i + (x.views p i).size < 2^48
  output : ptxHeapBase ≤ L.outAddrs 0 ∧ L.outAddrs 0 + 8*p.outLen < 2^48

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

theorem Param.x_eq (p : Param m) : p.gridX.toNat = p.grid := by simp [Dimensions.grid]

end SigabaNeo.Lattices.GPU.Switching
