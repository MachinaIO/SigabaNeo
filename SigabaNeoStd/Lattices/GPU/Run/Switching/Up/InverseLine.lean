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

def localKeep (p : Param (.up e)) (L : Layout (.up e)) (t : GridId p) : SymRegs :=
  (32,u t.2)::
  (35,u (8*(2048*t.1.val+t.2.val)))::
  (49,1024)::
  (50,u (addressOf .line t.2))::
  (110,p.q (p.invLimb t.1))::
  (111,Line.lo t.2)::
  common p L t

def localSeed (p : Param (.up e)) (L : Layout (.up e)) (t : GridId p) : SymRegs :=
  (26,tabPtr L (p.invLimb t.1))::
  (51,Line.number t.2 1)::
  (60,Line.number t.2 2)::
  (69,Line.number t.2 3)::
  localKeep p L t

def localRegs (p : Param (.up e)) (L : Layout (.up e)) (t : GridId p) : SymRegs :=
  (121,tabPtr L (p.invLimb t.1) + 65664)::
  (112,Line.row t.2 0)::
  (115,Line.high t.2 0)::
  (139,Line.row t.2 1)::
  (140,Line.high t.2 1)::
  (163,Line.row t.2 2)::
  (164,Line.high t.2 2)::
  (187,Line.row t.2 3)::
  (188,Line.high t.2 3)::
  localKeep p L t

theorem dit1 : Step p P x L true .s1 120 99 (localSeed p L) (localRegs p L) := by
  ditPacked (localRegs p L)

theorem dit2 : Step p P x L true .s2 220 103 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s2 with (localRegs p L)

theorem dit3 : Step p P x L true .s3 324 103 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s3 with (localRegs p L)

theorem dit4 : Step p P x L true .s4 428 103 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s4 with (localRegs p L)

theorem dit5 : Step p P x L true .s5 532 103 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s5 with (localRegs p L)

theorem dit6 : Step p P x L true .s6 636 103 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s6 with (localRegs p L)

theorem dit7 : Step p P x L true .s7 740 100 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s7 with (localRegs p L)

theorem ditLine : Chain p P x L .line true (Tile.order .line true) 120 841
    (localSeed p L) (localRegs p L) := by
  exact Chain.cons dit1 rfl rfl <|
    Chain.cons dit2 rfl rfl <|
    Chain.cons dit3 rfl rfl <|
    Chain.cons dit4 rfl rfl <|
    Chain.cons dit5 rfl rfl <|
    Chain.cons dit6 rfl rfl <|
    Chain.last dit7 rfl rfl

end Up

end SigabaNeo.Lattices.GPU.Switching
