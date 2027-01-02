import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Projection
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.White
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Norm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Digits
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Decision
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Proposal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Refine

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store Compiled Shape
open Sample (transformL transformR adjoint decision iterateGram)
variable {C : Context} {s : Shape} (u : Buffers)

/-- Everything after the white sampler runs on the resident output of
the previous launch, including public-key NTT tables from the input. -/
def check (h : s.Valid) :
    Kernel u (fun B ↦
      let C := Sample.publicAll s u B
      let D := Sample.lift s u C
      let E := (transformL s true (s.dim*s.components) 2).apply u D
      let F := (adjoint s).apply u E
      let G := (transformR s false (s.width*s.components) 2).apply u F
      Sample.compare s u .first 0 (Sample.norm s u G)) :=
  (publicAll s u h).chain (lift s u)
    |>.chain (Ntt.transform (transformL s true (s.dim*s.components) 2) u h)
    |>.chain (Matrix.multiply (adjoint s) u)
    |>.chain (Ntt.transform (transformR s false (s.width*s.components) 2) u h)
    |>.chain (Totals.norm s u)
    |>.chain (Judge.kernel (decision s u .first 0) u)

def propose (h : s.Valid) (x : Ram C) :=
  (WhiteNoise.proposal s u x).share (.constant 0 0) fun y _ ↦ Pass.run (check u h) y

theorem propose_eq (h : s.Valid) (x : Ram C) (r : C.Input) :
    view u ((propose u h x).bits r) = Sample.propose s u (x.read r) := by
  apply shared _ _ _ _ (fun v ↦ view u v = Sample.propose s u (x.read r))
  intro D d y _ hy _
  rw [Pass.run_eq,hy,WhiteNoise.proposal_eq _ _ _ _ h]
  rfl

def beginRound (s : Shape) (r : ℕ) : Kernel u (Sample.beginRound s u r) := by
  by_cases hr : r = 1
  · unfold Sample.beginRound
    simp only [ite_eq_left hr]
    exact Expansion.initDigits s u
  · unfold Sample.beginRound
    simp only [ite_eq_right hr]
    exact Pass.skip u 0

def refineOnce (h : s.Valid) (r : ℕ) : Kernel u (Sample.refineOnce s u r) :=
  (beginRound u s r).chain (Ntt.transform (transformL s true (s.width*planes) 2) u h)
    |>.chain (Matrix.multiply (iterateGram s) u)
    |>.chain (Ntt.transform (transformR s false (s.width*planes) 2) u h)
    |>.chain (Expansion.advance s u)
    |>.chain (Totals.dot s u)
    |>.chain (Judge.kernel (decision s u .refill r) u)

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan
