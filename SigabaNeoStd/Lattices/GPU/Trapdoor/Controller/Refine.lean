import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Products
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Statistics
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Digits
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Decision

/-! # Reusing the same proposal, workspace and comparison in each refinement -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

open Shape (planes)

def beginRound (s : Shape) (u : Buffers) (r : ℕ) (B : Bank) :=
  if r = 1 then initDigits s u B else B

def refineOnce (s : Shape) (u : Buffers) (r : ℕ) (B : Bank) :=
  let A := beginRound s u r B
  let C := (transformL s true (s.width*planes) 2).apply u A
  let D := (iterateGram s).apply u C
  let E := (transformR s false (s.width*planes) 2).apply u D
  let F := advance s u E
  let G := dot s u F
  compare s u .refill r G

theorem refine_run (h : Setup s .sample u) {r : ℕ} (pos : 0 < r)
    (le : r ≤ s.sampling.refinements) (B : Bank) :
    Runs u SampleOp.artifact (Launch.refineOnce s (u.addresses .sample) r) B
      (refineOnce s u r B) := by
  let A := beginRound s u r B
  let C := (transformL s true (s.width*planes) 2).apply u A
  let D := (iterateGram s).apply u C
  let E := (transformR s false (s.width*planes) 2).apply u D
  let F := advance s u E
  let G := dot s u F
  have fit := Launch.refineOnce_fits h.shape h.draw le
  simp only [Launch.refineOnce,Launch.all_append,Launch.all_cons,Launch.all_nil,and_true] at fit
  obtain ⟨⟨⟨⟨first,_⟩,_⟩,_⟩,af,df,rf⟩ := fit
  have init : Runs u SampleOp.artifact
      (if r = 1 then [Digits.Init.descriptor s (u.base 3) (u.base 3+s.drawBytes)] else []) B A := by
    by_cases eq : r = 1
    · rw [ite_eq_left eq] at first ⊢
      unfold A beginRound
      rw [ite_eq_left eq]
      exact .one (init_run h (Launch.all_cons.mp first).1 B)
    · rw [ite_eq_right eq]
      unfold A beginRound
      rw [ite_eq_right eq]
      exact .nil _
  have len := Nat.mul_pos h.shape.width_pos (by decide : 0 < planes)
  have f := left_run h true len (with_planes s) (cnt:=2) (by decide) A
  have mul := gram_run h C
  have inv := right_run h false len (with_planes s) (cnt:=2) (by decide) D
  have adv := advance_run h af E
  have prod := dot_run h df F
  have last := compare_run (m:=.refill) (r:=r) h
    ⟨h.shape,(fun e => nomatch e),fun _ => pos,le⟩ rf G
  exact (((init.append f).append mul).append inv).append (.cons adv (.cons prod (.one last)))

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
