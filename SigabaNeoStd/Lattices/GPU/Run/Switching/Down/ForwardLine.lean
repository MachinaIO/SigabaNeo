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

def outputSeed (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) : SymRegs :=
  (2977,address (u (L.outAddrs 0)) (Tile.line.word t.1 t.2))::
  (2971,u t.2)::
  (2980,1024)::
  (2981,u (addressOf .line t.2))::
  (2989,p.q (p.col t.1))::
  (2953,p.q (p.col t.1))::
  (2954,if add then address (u (L.inAddrs (quad add)))
    (8192*((p.row t.1+1)*p.l+p.col t.1)+2048*(t.1.val%4)) else 0)::
  (2955,p.limb (p.col t.1) 8)::
  (2956,p.limb (p.col t.1) 9)::
  (2957,p.limb (p.col t.1) 6)::
  (2958,p.limb (p.col t.1) 7)::
  (2960,u (2048*(t.1.val%4)))::
  (2961,if add then 0 else 1)::
  (2972,u t.2)::
  post3 p L t

def outputRegs (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) : SymRegs :=
  (2990,Line.lo t.2)::
  (2994,Line.high t.2 0)::
  (3023,Line.high t.2 1)::
  (3048,Line.high t.2 2)::
  (3073,Line.high t.2 3)::
  outputSeed p L t

theorem dif7 : Step p P x L false .s7 3269 114 (outputSeed p L) (outputRegs p L) := by
  difStage Pass.s7 with (outputRegs p L)

theorem dif6 : Step p P x L false .s6 3384 105 (outputRegs p L) (outputRegs p L) := by
  difStage Pass.s6 with (outputRegs p L)

theorem dif5 : Step p P x L false .s5 3490 105 (outputRegs p L) (outputRegs p L) := by
  difStage Pass.s5 with (outputRegs p L)

theorem dif4 : Step p P x L false .s4 3596 105 (outputRegs p L) (outputRegs p L) := by
  difStage Pass.s4 with (outputRegs p L)

theorem dif3 : Step p P x L false .s3 3702 105 (outputRegs p L) (outputRegs p L) := by
  difStage Pass.s3 with (outputRegs p L)

theorem dif2 : Step p P x L false .s2 3808 105 (outputRegs p L) (outputRegs p L) := by
  difStage Pass.s2 with (outputRegs p L)

theorem dif1 : Step p P x L false .s1 3914 94 (outputRegs p L) (outputRegs p L) := by
  difPacked (outputRegs p L)

theorem difLine : Chain p P x L .line false (Tile.order .line false) 3269 4009
    (outputSeed p L) (outputRegs p L) := by
  exact Chain.cons dif7 rfl rfl <|
    Chain.cons dif6 rfl rfl <|
    Chain.cons dif5 rfl rfl <|
    Chain.cons dif4 rfl rfl <|
    Chain.cons dif3 rfl rfl <|
    Chain.cons dif2 rfl rfl <|
    Chain.last dif1 rfl rfl

end Down

end SigabaNeo.Lattices.GPU.Switching
