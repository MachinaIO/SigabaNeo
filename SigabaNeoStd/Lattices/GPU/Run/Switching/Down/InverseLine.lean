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

def localKeep (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) : SymRegs :=
  (35,u t.2)::
  (36,u t.2)::
  (42,1024)::
  (43,u (addressOf .line t.2))::
  (56,u (2048*t.1.val))::
  (57,p.q p.l)::
  (58,Line.lo t.2)::
  common p L t

def localSeed (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) : SymRegs :=
  (55,tabPtr L p.l)::
  (44,Line.number t.2 1)::
  (46,Line.number t.2 2)::
  (48,Line.number t.2 3)::
  localKeep p L t

def localRegs (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) : SymRegs :=
  (68,tabPtr L p.l + 65664)::
  (59,Line.row t.2 0)::
  (62,Line.high t.2 0)::
  (86,Line.row t.2 1)::
  (87,Line.high t.2 1)::
  (110,Line.row t.2 2)::
  (111,Line.high t.2 2)::
  (134,Line.row t.2 3)::
  (135,Line.high t.2 3)::
  localKeep p L t

theorem dit1 : Step p P x L true .s1 67 99 (localSeed p L) (localRegs p L) := by
  ditPacked (localRegs p L)

theorem dit2 : Step p P x L true .s2 167 103 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s2 with (localRegs p L)

theorem dit3 : Step p P x L true .s3 271 103 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s3 with (localRegs p L)

theorem dit4 : Step p P x L true .s4 375 103 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s4 with (localRegs p L)

theorem dit5 : Step p P x L true .s5 479 103 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s5 with (localRegs p L)

theorem dit6 : Step p P x L true .s6 583 103 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s6 with (localRegs p L)

theorem dit7 : Step p P x L true .s7 687 100 (localRegs p L) (localRegs p L) := by
  ditStage Pass.s7 with (localRegs p L)

theorem ditLine : Chain p P x L .line true (Tile.order .line true) 67 788
    (localSeed p L) (localRegs p L) := by
  exact Chain.cons dit1 rfl rfl <|
    Chain.cons dit2 rfl rfl <|
    Chain.cons dit3 rfl rfl <|
    Chain.cons dit4 rfl rfl <|
    Chain.cons dit5 rfl rfl <|
    Chain.cons dit6 rfl rfl <|
    Chain.last dit7 rfl rfl

end Down

end SigabaNeo.Lattices.GPU.Switching
