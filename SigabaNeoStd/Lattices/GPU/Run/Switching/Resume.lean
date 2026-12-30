import SigabaNeoStd.Lattices.GPU.Run.Switching.Snapshots
import SigabaNeoStd.Lattices.GPU.Run.Switching.Up.First
import SigabaNeoStd.Lattices.GPU.Run.Switching.Down.First
import SigabaNeoStd.Lattices.GPU.Run.Switching.Second
import SigabaNeoStd.Lattices.GPU.Run.Switching.Up.Fourth
import SigabaNeoStd.Lattices.GPU.Run.Switching.Down.Fourth

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000


open Coop

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


theorem beginOne (D : Device p P x L) (c : Fin p.grid) : D.work1.Body c (initial P) := by
  apply job.body D
  have init : At c (initial P) 0 (initialRegs p) := fun t _ => D.start t
  have stable : Stable P (initial P).mem := fun _ _ => rfl
  cases m
  · exact Up.first D stable init
  · exact Down.first D stable init

variable {M : Mem}

theorem resumeTwo (D : Device p P x L) (fixed : Stable P M)
    (data : Snapshot p .column 3 (p.localView x) (scratchReady p) M) : (D.work2 M).Resume := by
  apply job.resume (start := D.one) (last := D.two) D fixed
  intro c y inc stable init
  rw [show secondBegin m-1+1 = secondBegin m by cases m <;> rfl] at init
  apply second D stable init
  intro hc
  refine job.data ?_ inc (data c hc)
  intro l hl
  rw [secondRoute,ite_eq_left hc]
  exact Or.inl (Or.inr hl)

theorem resumeThree (D : Device p P x L) (fixed : Stable P M)
    (data : Snapshot p .column 3 (p.coeffView x) (scratchReady p) M) : (D.work3 M).Resume := by
  apply job.resume (start := D.two) (last := D.three) D fixed
  intro c y inc stable init
  rw [show Lift.launchPC m-1+1 = Lift.launchPC m by cases m <;> rfl] at init
  apply third D stable init
  intro hc
  have hl := p.read_lt c
  let d : Fin p.grid := ⟨_,hl.trans_le p.bound.1⟩
  refine job.data ?_ inc (data d hl)
  intro l h
  rw [thirdRoute,ite_eq_right hc]
  exact Or.inl (Or.inr h)

theorem resumeFour (D : Device p P x L) (fixed : Stable P M)
    (data : Snapshot p .line 6 (p.outerView x) (fun c => ¬p.skip c) M) : (D.work4 M).Resume := by
  apply job.resume (start := D.three) (last := D.four) D fixed
  intro c y inc stable init
  rw [show fourthBegin m-1+1 = fourthBegin m by cases m <;> rfl] at init
  have ready (hc : ¬p.skip c) : Contains .line 6 c (p.outerView x) y.mem := by
    refine job.data ?_ inc (data c hc)
    intro l hl
    rw [fourthRoute,ite_eq_right hc]
    exact Or.inl (Or.inr hl)
  cases m
  · exact Up.fourth D stable init ready
  · exact Down.fourth D stable init ready

end SigabaNeo.Lattices.GPU.Switching
