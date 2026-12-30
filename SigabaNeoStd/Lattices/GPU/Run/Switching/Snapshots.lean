import SigabaNeoStd.Lattices.GPU.Run.Switching.Job
import SigabaNeoStd.Lattices.GPU.Run.Switching.Up.Links
import SigabaNeoStd.Lattices.GPU.Run.Switching.Down.Links

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000


open Coop

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}


/-! Boundaries between the phases. A snapshot records just the words
consumed by the next phase. Neither the unused tail of scratch nor a
skipped diagonal is required to be initialized. -/

def exitPC : Mode → ℕ
  | .up _ => 4070 | .down _ => 4394

namespace Device

def one (D : Device p P x L) :
    Link P false (firstEnd m) (secondBegin m-1) (pre1 p L) (post1 p L) := by
  cases m
  · exact Up.link1 D
  · exact Down.link1 D

def two (D : Device p P x L) :
    Link P true (secondEnd m) (Lift.launchPC m-1) (pre2 p L) (post2 p L) := by
  cases m
  · exact Up.link2 D
  · exact Down.link2 D

def three (D : Device p P x L) :
    Link P false (thirdEnd m) (fourthBegin m-1) (pre3 p L) (post3 p L) := by
  cases m
  · exact Up.link3 D
  · exact Down.link3 D

def four (D : Device p P x L) :
    Link P true (fourthEnd m) (exitPC m-1) (pre4 p L) (doneRegs p) := by
  cases m
  · exact Up.link4 D
  · exact Down.link4 D

def work1 (D : Device p P x L) :=
  job (.empty P true) D.one (firstRoute p) 3 (p.localView x) P.init

def work2 (D : Device p P x L) (M : Mem) :=
  job D.one.gate D.two (secondRoute p) 3 (p.coeffView x) M

def work3 (D : Device p P x L) (M : Mem) :=
  job D.two.gate D.three (thirdRoute p) 6 (p.outerView x) M

def work4 (D : Device p P x L) (M : Mem) :=
  job D.three.gate D.four (fourthRoute p) 6 (p.output x) M

end Device

def Snapshot (p : Param m) (a : Tile) (k : ℕ) (v : Values)
    (ready : Fin p.grid → Prop) (M : Mem) :=
  ∀ c : Fin p.grid, ready c → Contains a k c v M

def scratchReady (p : Param m) (c : Fin p.grid) := c.val < 4*p.rows

variable {M N : Mem}

theorem afterOne (D : Device p P x L) (writes : ∀ c, D.work1.Output c N) :
    Snapshot p .column 3 (p.localView x) (scratchReady p) N := by
  intro c hc i hi
  let j := Tile.column.word c i
  have h : Tile.line.owner j < 4*p.rows := Tile.line.owner_lt (Tile.column.word_lt hc hi)
  let d : Fin p.grid := ⟨_,h.trans_le p.bound.1⟩
  apply job.has (writes d)
  intro l e
  rw [firstRoute,ite_eq_left (show d.val < 4*p.rows from h)]
  exact strip.covers .line 3 j e

theorem afterTwo (D : Device p P x L) (writes : ∀ c, (D.work2 M).Output c N) :
    Snapshot p .column 3 (p.coeffView x) (scratchReady p) N := by
  intro c hc i hi
  unfold scratchReady at hc
  apply job.has (writes c)
  intro l e
  rw [secondRoute,ite_eq_left hc]
  exact ⟨i,hi,e⟩

theorem afterThree (D : Device p P x L) (writes : ∀ c, (D.work3 M).Output c N) :
    Snapshot p .line 6 (p.outerView x) (fun c => ¬p.skip c) N := by
  intro c hc i hi
  let j := Tile.line.word c i
  have h : Tile.column.owner j < p.grid := by
    rw [p.tiles]
    exact Tile.column.owner_lt (p.out_lt c .line hi)
  let d : Fin p.grid := ⟨_,h⟩
  have off : ¬p.skip d := fun e => hc ((p.skip_word c .line hi).mp e)
  apply job.has (writes d)
  intro l e
  rw [thirdRoute,ite_eq_right off]
  exact strip.covers .column 6 j e

theorem afterFour (D : Device p P x L) (writes : ∀ c, (D.work4 M).Output c N) :
    ∀ i < p.outLen, hasWord N 6 i (p.output x i) := by
  intro i hi
  have h : Tile.line.owner i < p.grid := by
    rw [p.tiles]
    exact Tile.line.owner_lt hi
  let d : Fin p.grid := ⟨_,h⟩
  apply job.has (writes d)
  intro l e
  unfold fourthRoute
  split <;> exact strip.covers .line 6 i e

end SigabaNeo.Lattices.GPU.Switching
