import SigabaNeoStd.Lattices.GPU.Run.Switching.Replay
import SigabaNeoStd.Lattices.GPU.Run.Switching.Pipeline

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000


namespace Up

open Coop
variable {e : ℕ} {p : Param (.up e)} {P : Machine (GridId p)} {x : Data}
  {L : Layout (.up e)} {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

def outerKeep (p : Param (.up e)) (L : Layout (.up e)) (t : GridId p) : SymRegs :=
  (802,p.q (p.invLimb t.1))::
  (898,shrw 64 (p.q (p.invLimb t.1)) 1)::
  (808,u (Tile.column.pos t.1 (pid t.2 0)))::
  (822,u (Tile.column.pos t.1 (pid t.2 1)))::
  (834,u (Tile.column.pos t.1 (pid t.2 2)))::
  (846,u (Tile.column.pos t.1 (pid t.2 3)))::
  (857,u (Tile.column.pos t.1 (pid t.2 4)))::
  (868,u (Tile.column.pos t.1 (pid t.2 5)))::
  (879,u (Tile.column.pos t.1 (pid t.2 6)))::
  (890,u (Tile.column.pos t.1 (pid t.2 7)))::
  (812,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 0)))::
  (825,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 1)))::
  (837,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 2)))::
  (849,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 3)))::
  (860,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 4)))::
  (871,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 5)))::
  (882,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 6)))::
  (893,address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 7)))::
  (817,u (addressOf .column (pid t.2 0)))::
  (829,u (addressOf .column (pid t.2 1)))::
  (841,u (addressOf .column (pid t.2 2)))::
  (853,u (addressOf .column (pid t.2 3)))::
  (864,u (addressOf .column (pid t.2 4)))::
  (875,u (addressOf .column (pid t.2 5)))::
  (886,u (addressOf .column (pid t.2 6)))::
  (897,u (addressOf .column (pid t.2 7)))::
  keep1 p L t

def outerRegs (p : Param (.up e)) (L : Layout (.up e)) (t : GridId p) : SymRegs :=
  (899,p.q (p.invLimb t.1))::
  (805,Column.lo t.2)::
  (806,Column.col t.1 t.2)::
  (816,1024)::
  (818,Line.number t.2 1)::
  (830,Line.number t.2 2)::
  (842,Line.number t.2 3)::
  (803,Column.row t.2 0)::
  (819,Column.row t.2 1)::
  (831,Column.row t.2 2)::
  (843,Column.row t.2 3)::
  (804,Column.high t.2 0)::
  (820,Column.high t.2 1)::
  (832,Column.high t.2 2)::
  (844,Column.high t.2 3)::
  outerKeep p L t

theorem dit8 : Step p P x L true .s8 985 101 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s8 with (outerRegs p L)

theorem dit9 : Step p P x L true .s9 1087 136 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s9 with (outerRegs p L)

theorem dit10 : Step p P x L true .s10 1224 136 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s10 with (outerRegs p L)

theorem dit11 : Step p P x L true .s11 1361 136 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s11 with (outerRegs p L)

theorem dit12 : Step p P x L true .s12 1498 136 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s12 with (outerRegs p L)

theorem dit13 : Step p P x L true .s13 1635 132 (outerRegs p L) (outerRegs p L) := by
  ditStage Pass.s13 with (outerRegs p L)

theorem ditColumn : Chain p P x L .column true (Tile.order .column true) 985 1768
    (outerRegs p L) (outerRegs p L) := by
  exact Chain.cons dit8 rfl rfl <|
    Chain.cons dit9 rfl rfl <|
    Chain.cons dit10 rfl rfl <|
    Chain.cons dit11 rfl rfl <|
    Chain.cons dit12 rfl rfl <|
    Chain.last dit13 rfl rfl

end Up

end SigabaNeo.Lattices.GPU.Switching
