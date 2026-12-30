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

def forwardKeep (p : Param (.up e)) (L : Layout (.up e)) (t : GridId p) : SymRegs :=
  (2117,u (t.1.val/4))::
  (1785,u (Tile.column.pos t.1 (pid t.2 0)))::
  (1825,u (Tile.column.pos t.1 (pid t.2 1)))::
  (1863,u (Tile.column.pos t.1 (pid t.2 2)))::
  (1901,u (Tile.column.pos t.1 (pid t.2 3)))::
  (1939,u (Tile.column.pos t.1 (pid t.2 4)))::
  (1984,u (Tile.column.pos t.1 (pid t.2 5)))::
  (2030,u (Tile.column.pos t.1 (pid t.2 6)))::
  (2078,u (Tile.column.pos t.1 (pid t.2 7)))::
  (1820,u (addressOf .column (pid t.2 0)))::
  (1858,u (addressOf .column (pid t.2 1)))::
  (1896,u (addressOf .column (pid t.2 2)))::
  (1934,u (addressOf .column (pid t.2 3)))::
  (1979,u (addressOf .column (pid t.2 4)))::
  (2025,u (addressOf .column (pid t.2 5)))::
  (2073,u (addressOf .column (pid t.2 6)))::
  (2137,u (addressOf .column (pid t.2 7)))::
  pairRegs p L t

def forwardRegs (p : Param (.up e)) (L : Layout (.up e)) (t : GridId p) : SymRegs :=
  (2138,p.q (p.col t.1))::
  (1783,Column.col t.1 t.2)::
  (2099,Column.lo t.2)::
  (2115,1024)::
  (2101,Line.number t.2 0)::
  (2103,Line.number t.2 1)::
  (2109,Line.number t.2 2)::
  (2107,Line.number t.2 3)::
  (2106,Column.row t.2 0)::
  (2105,Column.row t.2 1)::
  (2110,Column.row t.2 2)::
  (2108,Column.row t.2 3)::
  (2114,Column.high t.2 0)::
  (2113,Column.high t.2 1)::
  (2112,Column.high t.2 2)::
  (2111,Column.high t.2 3)::
  forwardKeep p L t

theorem dif13 : Step p P x L false .s13 2340 132 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s13 with (forwardRegs p L)

theorem dif12 : Step p P x L false .s12 2473 136 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s12 with (forwardRegs p L)

theorem dif11 : Step p P x L false .s11 2610 136 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s11 with (forwardRegs p L)

theorem dif10 : Step p P x L false .s10 2747 136 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s10 with (forwardRegs p L)

theorem dif9 : Step p P x L false .s9 2884 136 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s9 with (forwardRegs p L)

theorem dif8 : Step p P x L false .s8 3021 101 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s8 with (forwardRegs p L)

theorem difColumn : Chain p P x L .column false (Tile.order .column false) 2340 3123
    (forwardRegs p L) (forwardRegs p L) := by
  exact Chain.cons dif13 rfl rfl <|
    Chain.cons dif12 rfl rfl <|
    Chain.cons dif11 rfl rfl <|
    Chain.cons dif10 rfl rfl <|
    Chain.cons dif9 rfl rfl <|
    Chain.last dif8 rfl rfl

end Up

end SigabaNeo.Lattices.GPU.Switching
