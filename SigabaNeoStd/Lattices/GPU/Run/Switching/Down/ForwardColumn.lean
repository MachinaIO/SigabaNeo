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

def forwardKeep (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) : SymRegs :=
  (2146,u (t.1.val/4))::
  (1792,u (Tile.column.pos t.1 (pid t.2 0)))::
  (1832,u (Tile.column.pos t.1 (pid t.2 1)))::
  (1871,u (Tile.column.pos t.1 (pid t.2 2)))::
  (1917,u (Tile.column.pos t.1 (pid t.2 3)))::
  (1963,u (Tile.column.pos t.1 (pid t.2 4)))::
  (2013,u (Tile.column.pos t.1 (pid t.2 5)))::
  (2064,u (Tile.column.pos t.1 (pid t.2 6)))::
  (2114,u (Tile.column.pos t.1 (pid t.2 7)))::
  (1827,u (addressOf .column (pid t.2 0)))::
  (1866,u (addressOf .column (pid t.2 1)))::
  (1912,u (addressOf .column (pid t.2 2)))::
  (1958,u (addressOf .column (pid t.2 3)))::
  (2008,u (addressOf .column (pid t.2 4)))::
  (2059,u (addressOf .column (pid t.2 5)))::
  (2109,u (addressOf .column (pid t.2 6)))::
  (2172,u (addressOf .column (pid t.2 7)))::
  pairRegs p L t

def forwardRegs (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) : SymRegs :=
  (2173,p.q (p.col t.1))::
  (1790,Column.col t.1 t.2)::
  (2152,Column.lo t.2)::
  (2151,1024)::
  (2134,Line.number t.2 0)::
  (2141,Line.number t.2 1)::
  (2137,Line.number t.2 2)::
  (2143,Line.number t.2 3)::
  (2139,Column.row t.2 0)::
  (2142,Column.row t.2 1)::
  (2138,Column.row t.2 2)::
  (2144,Column.row t.2 3)::
  (2150,Column.high t.2 0)::
  (2149,Column.high t.2 1)::
  (2148,Column.high t.2 2)::
  (2147,Column.high t.2 3)::
  forwardKeep p L t

theorem dif13 : Step p P x L false .s13 2375 132 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s13 with (forwardRegs p L)

theorem dif12 : Step p P x L false .s12 2508 136 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s12 with (forwardRegs p L)

theorem dif11 : Step p P x L false .s11 2645 136 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s11 with (forwardRegs p L)

theorem dif10 : Step p P x L false .s10 2782 136 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s10 with (forwardRegs p L)

theorem dif9 : Step p P x L false .s9 2919 136 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s9 with (forwardRegs p L)

theorem dif8 : Step p P x L false .s8 3056 101 (forwardRegs p L) (forwardRegs p L) := by
  difStage Pass.s8 with (forwardRegs p L)

theorem difColumn : Chain p P x L .column false (Tile.order .column false) 2375 3158
    (forwardRegs p L) (forwardRegs p L) := by
  exact Chain.cons dif13 rfl rfl <|
    Chain.cons dif12 rfl rfl <|
    Chain.cons dif11 rfl rfl <|
    Chain.cons dif10 rfl rfl <|
    Chain.cons dif9 rfl rfl <|
    Chain.last dif8 rfl rfl

end Down

end SigabaNeo.Lattices.GPU.Switching
