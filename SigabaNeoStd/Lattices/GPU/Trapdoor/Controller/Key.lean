import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Towers
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Gram
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.KeyStats

/-! # Execution of the complete key generation schedule -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


def prepare (s : Shape) (u : Buffers) (τ : WordTape) (B : Bank) :=
  let A := prepareAll s u τ B
  let C := (forward s).apply u A
  let D := (gramProduct s).apply u C
  let E := identity s u D
  let F := (inverse s).apply u E
  let G := norm s u F
  (restore s).apply u G

variable {s : Shape} {u : Buffers} {B : Bank} {τ : WordTape}

/-- This is the schedule of the CUDA host, including each root table,
each public prime, the conjugate product, the two choices of Gram storage
and the final forward transform. No success condition on the tape is used. -/
theorem run (h : Setup s .key u) (tape : coins s τ B) :
    Runs u KeyOp.artifact (Launch.prepare s (u.addresses .key)) B (prepare s u τ B) := by
  let A := prepareAll s u τ B
  let C := (forward s).apply u A
  let D := (gramProduct s).apply u C
  let E := identity s u D
  let F := (inverse s).apply u E
  let G := norm s u F
  have fit := Launch.prepare_fits h.shape h.key
  unfold Launch.prepare at fit
  dsimp only at fit
  rw [Launch.all_append,Launch.all_append,Launch.all_append,Launch.all_append,
    Launch.all_append,Launch.all_append] at fit
  obtain ⟨⟨⟨⟨⟨⟨front,_⟩,_⟩,idFit⟩,_⟩,normFit⟩,_⟩ := fit
  have start := prepareAll_run h tape front
  have f := (forward_valid h).keyRuns A
  have p := gram_run h C
  have diag := identity_run h (Launch.all_cons.mp idFit).1 D
  have inv := (inverse_valid h).keyRuns E
  have reduce := norm_run h (Launch.all_cons.mp normFit).1 F
  have last := (restore_valid h).keyRuns G
  rw [forward,small_calls] at f
  rw [inverse,small_calls,inverse_ptr] at inv
  rw [restore,small_calls] at last
  exact ((((((start.append f).append p).append (.one diag)).append inv).append
    (.one reduce)).append last)

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key
