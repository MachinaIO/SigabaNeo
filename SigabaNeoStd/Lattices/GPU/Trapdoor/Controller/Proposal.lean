import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.White
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.PublicProposal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Products
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Statistics
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Decision

/-! # One full perturbation proposal and its initial acceptance test -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

def propose (s : Shape) (u : Buffers) (B : Bank) :=
  let A := white s u B
  let C := publicAll s u A
  let D := lift s u C
  let E := (transformL s true (s.dim*s.components) 2).apply u D
  let F := (adjoint s).apply u E
  let G := (transformR s false (s.width*s.components) 2).apply u F
  let H := norm s u G
  compare s u .first 0 H

theorem propose_run (h : Setup s .sample u) (B : Bank) :
    Runs u SampleOp.artifact (Launch.propose s (u.addresses .sample)) B (propose s u B) := by
  let A := white s u B
  let C := publicAll s u A
  let D := lift s u C
  let E := (transformL s true (s.dim*s.components) 2).apply u D
  let F := (adjoint s).apply u E
  let G := (transformR s false (s.width*s.components) 2).apply u F
  let H := norm s u G
  have fit := Launch.propose_fits h.shape h.draw h.perturb
  simp only [Launch.propose,Launch.all_append,Launch.all_cons,Launch.all_nil,and_true] at fit
  obtain ⟨⟨⟨⟨⟨⟨wf,pf⟩,lf⟩,_⟩,_⟩,_⟩,nf,df⟩ := fit
  have w := white_run h wf B
  have p := publicAll_run h pf A
  have l := lift_run h lf C
  have f := left_run h true (Nat.mul_pos (dim_pos h.shape) s.components_range.1)
    (components s) (cnt:=2) (by decide) D
  have mul := adjoint_run h E
  have inv := right_run h false (Nat.mul_pos h.shape.width_pos s.components_range.1)
    (with_extra s) (cnt:=2) (by decide) F
  have n := norm_run h nf G
  have last := compare_run (m:=.first) (r:=0) h
    ⟨h.shape,fun _ => rfl,(fun e => nomatch e),Nat.zero_le _⟩ df H
  exact ((((((Runs.one w).append p).append (.one l)).append f).append mul).append inv).append
    (.cons n (.one last))

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
