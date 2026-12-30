import SigabaNeoStd.Lattices.GPU.Run.Switching.Exit
import SigabaNeoStd.Lattices.GPU.Run.Switching.Resume
import SigabaNeoStd.Lattices.GPU.Run.Switching.Launch

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000


open Coop

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


/-! Compose the four grid waves and the exit paths, retaining the
actual output words and the four bytes of the final counter. -/

theorem executes (D : Device p P x L) (init : Has P.init 0) :
    Executes P p.sizes 0 (views p x) := by
  have fixed : Stable P P.init := fun _ _ => rfl
  refine Job.beginRun (J := D.work1) (x := initial P) D.geometry p.small
    (separation (k := 3) D rfl (by decide) (firstFits (p := p))) rfl rfl init
    (fun _ _ _ => rfl) (beginOne D) ?_
  intro y v a q
  have ay := job.save fixed rfl (firstFits (p := p) 0) (a 0)
  refine Job.middle (J := D.work2 y.mem) D.geometry p.small
    (separation (k := 3) D rfl (by decide) (secondFits (p := p))) rfl v
    (fun _ _ _ => rfl) q (resumeTwo D ay (afterOne D a)) ?_
  intro z w b h
  have bz := job.save ay rfl (secondFits (p := p) 0) (b 0)
  refine Job.middle (J := D.work3 z.mem) D.geometry p.small
    (separation (k := 6) D rfl (by decide) (thirdFits (p := p))) rfl w
    (fun _ _ _ => rfl) h (resumeThree D bz (afterTwo D b)) ?_
  intro u vw d k
  have du := job.save bz rfl (thirdFits (p := p) 0) (d 0)
  refine Job.middle (J := D.work4 u.mem) D.geometry p.small
    (separation (k := 6) D rfl (by decide) (fourthFits (p := p))) rfl vw
    (fun _ _ _ => rfl) k (resumeFour D du (afterThree D d)) ?_
  intro l zero f last
  exact complete D last zero (afterFour D f)

def program : Mode → PtxProgram
  | .up _ => tableModUp_prog
  | .down _ => tableModDown_prog

theorem terminates (p : Param m) (x : Data) (coins : ByteArray) :
    Block.semantics.Terminates (program m) (some p.config) p.params m.inputs 1 (x.views p)
      (fun _ => 8) coins p.sizes (fun _ => 8) p.scratch [] 0 (views p x) := by
  refine ⟨p.config,rfl,p.x_eq.symm ▸ p.grid_pos,Nat.zero_lt_one,Nat.zero_lt_one,
    by change 0 < 256;decide,Nat.zero_lt_one,Nat.zero_lt_one,?_⟩
  intro L ok scratch outs
  have eq : (program m).decoded = decoded m := by cases m <;> rfl
  rw [eq]
  refine ⟨admitted p x coins L ok scratch outs,
    executes (device p x coins L ok scratch outs) ?_⟩
  intro j hj
  change (actual p x coins L scratch outs).init (decoded m) (.heap 5 j) = _
  simp only [KLaunch.init,Loc.init,actual,abiLaunch,List.append_assoc,List.cons_append,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.bind_some,hj,↓reduceIte,bits,
    Nat.zero_div,Nat.zero_mod]
  rfl

end SigabaNeo.Lattices.GPU.Switching
