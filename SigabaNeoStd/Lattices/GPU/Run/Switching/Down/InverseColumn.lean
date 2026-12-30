import SigabaNeoStd.Lattices.GPU.Run.Switching.Replay
import SigabaNeoStd.Lattices.GPU.Run.Switching.Pipeline

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000


namespace Down

open Coop
variable {add : Bool} {p : Param (.down add)} {P : Machine (GridId p)} {x : Data}
  {L : Layout (.down add)} {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

def outerKeep (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) : SymRegs :=
  (751,p.q (p.invLimb t.1))::
  (850,shrw 64 (p.q (p.invLimb t.1)) 1)::
  (752,p.limb p.l 4)::
  (753,p.limb p.l 5)::
  (761,u (Tile.column.pos t.1 (pid t.2 0)))::
  (774,u (Tile.column.pos t.1 (pid t.2 1)))::
  (786,u (Tile.column.pos t.1 (pid t.2 2)))::
  (798,u (Tile.column.pos t.1 (pid t.2 3)))::
  (809,u (Tile.column.pos t.1 (pid t.2 4)))::
  (820,u (Tile.column.pos t.1 (pid t.2 5)))::
  (831,u (Tile.column.pos t.1 (pid t.2 6)))::
  (842,u (Tile.column.pos t.1 (pid t.2 7)))::
  (764,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 0)))::
  (777,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 1)))::
  (789,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 2)))::
  (801,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 3)))::
  (812,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 4)))::
  (823,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 5)))::
  (834,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 6)))::
  (845,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 7)))::
  (769,u (addressOf .column (pid t.2 0)))::
  (781,u (addressOf .column (pid t.2 1)))::
  (793,u (addressOf .column (pid t.2 2)))::
  (805,u (addressOf .column (pid t.2 3)))::
  (816,u (addressOf .column (pid t.2 4)))::
  (827,u (addressOf .column (pid t.2 5)))::
  (838,u (addressOf .column (pid t.2 6)))::
  (849,u (addressOf .column (pid t.2 7)))::
  keep1 p L t

def outerRegs (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) : SymRegs :=
  (851,p.q (p.invLimb t.1))::
  (758,Column.lo t.2)::
  (759,Column.col t.1 t.2)::
  (768,1024)::
  (770,Line.number t.2 1)::
  (782,Line.number t.2 2)::
  (794,Line.number t.2 3)::
  (756,Column.row t.2 0)::
  (771,Column.row t.2 1)::
  (783,Column.row t.2 2)::
  (795,Column.row t.2 3)::
  (757,Column.high t.2 0)::
  (772,Column.high t.2 1)::
  (784,Column.high t.2 2)::
  (796,Column.high t.2 3)::
  outerKeep p L t

theorem dit8 : Step p P x L true .s8 937 101 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s8 with (outerRegs p L)

theorem dit9 : Step p P x L true .s9 1039 136 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s9 with (outerRegs p L)

theorem dit10 : Step p P x L true .s10 1176 136 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s10 with (outerRegs p L)

theorem dit11 : Step p P x L true .s11 1313 136 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s11 with (outerRegs p L)

theorem dit12 : Step p P x L true .s12 1450 136 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s12 with (outerRegs p L)

theorem dit13 : Step p P x L true .s13 1587 132 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s13 with (outerRegs p L)

theorem ditColumn : Chain p P x L .column true (Tile.order .column true) 937 1720
    (outerRegs p L) (outerRegs p L) := by
  exact Chain.cons dit8 rfl rfl <|
    Chain.cons dit9 rfl rfl <|
    Chain.cons dit10 rfl rfl <|
    Chain.cons dit11 rfl rfl <|
    Chain.cons dit12 rfl rfl <|
    Chain.last dit13 rfl rfl

end Down

end SigabaNeo.Lattices.GPU.Switching
