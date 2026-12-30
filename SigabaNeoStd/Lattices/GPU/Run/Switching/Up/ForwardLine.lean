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

def outputSeed (p : Param (.up e)) (L : Layout (.up e)) (t : GridId p) : SymRegs :=
  (2924,address (u (L.outAddrs 0)) (Tile.line.word t.1 t.2))::
  (2997,u t.2)::
  (3000,1024)::
  (3001,u (addressOf .line t.2))::
  (3009,p.q (p.col t.1))::
  post3 p L t

def outputRegs (p : Param (.up e)) (L : Layout (.up e)) (t : GridId p) : SymRegs :=
  (3010,Line.lo t.2)::
  (3014,Line.high t.2 0)::
  (3043,Line.high t.2 1)::
  (3068,Line.high t.2 2)::
  (3093,Line.high t.2 3)::
  outputSeed p L t

theorem dif7 : Step p P x L false .s7 3298 114 (outputSeed p L) (outputRegs p L) := by
  difStage Pass.s7 with (outputRegs p L)

theorem dif6 : Step p P x L false .s6 3413 105 (outputRegs p L) (outputRegs p L) := by
  difStage Pass.s6 with (outputRegs p L)

theorem dif5 : Step p P x L false .s5 3519 105 (outputRegs p L) (outputRegs p L) := by
  difStage Pass.s5 with (outputRegs p L)

theorem dif4 : Step p P x L false .s4 3625 105 (outputRegs p L) (outputRegs p L) := by
  difStage Pass.s4 with (outputRegs p L)

theorem dif3 : Step p P x L false .s3 3731 105 (outputRegs p L) (outputRegs p L) := by
  difStage Pass.s3 with (outputRegs p L)

theorem dif2 : Step p P x L false .s2 3837 105 (outputRegs p L) (outputRegs p L) := by
  difStage Pass.s2 with (outputRegs p L)

theorem dif1 : Step p P x L false .s1 3943 94 (outputRegs p L) (outputRegs p L) := by
  difPacked (outputRegs p L)

theorem difLine : Chain p P x L .line false (Tile.order .line false) 3298 4038
    (outputSeed p L) (outputRegs p L) := by
  exact Chain.cons dif7 rfl rfl <|
    Chain.cons dif6 rfl rfl <|
    Chain.cons dif5 rfl rfl <|
    Chain.cons dif4 rfl rfl <|
    Chain.cons dif3 rfl rfl <|
    Chain.cons dif2 rfl rfl <|
    Chain.last dif1 rfl rfl

end Up

end SigabaNeo.Lattices.GPU.Switching
