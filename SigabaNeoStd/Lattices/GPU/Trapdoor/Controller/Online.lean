import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Products
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Gadget
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Project

/-! # The complete online stage including the correction and terminal status -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

def online (s : Shape) (u : Buffers) (B : Bank) :=
  let A := gadgets s u B
  let C := (transformR s true s.width s.corrections).apply u A
  let D := (correct s).apply u C
  let E := (transformL s false s.m s.corrections).apply u D
  finish s u E

theorem online_run (h : Setup s .sample u) (B : Bank) :
    Runs u SampleOp.artifact (Launch.finish s (u.addresses .sample)) B (online s u B) := by
  let A := gadgets s u B
  let C := (transformR s true s.width s.corrections).apply u A
  let D := (correct s).apply u C
  let E := (transformL s false s.m s.corrections).apply u D
  have c : (u.addresses .sample).coins < 2^64 := by
    have := h.perturb
    unfold Shape.perturbWords at this
    omega
  have t : u.base 8 < 2^64 := by
    have room : u.base 8+8*s.count*s.n ≤ 2^64 := h.room (k:=8) (by decide)
    have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8) h.shape.towers.1) h.shape.n_pos
    omega
  have o : u.base 6 < 2^64 := by
    have room : u.base 6+(s.outStatus+8) ≤ 2^64 := h.room (k:=6) (by decide)
    omega
  have fit := Launch.finish_fits h.shape h.draw c t o
  simp only [Launch.finish,Launch.all_append,Launch.all_cons,Launch.all_nil,and_true] at fit
  obtain ⟨⟨⟨⟨gf,_⟩,_⟩,_⟩,ff⟩ := fit
  have g := gadgets_run h gf B
  have f := right_run h true h.shape.width_pos (width_stride s) s.corrections_range A
  have mul := correct_run h C
  have inv := left_run h false h.shape.m_range.1 (columns s) s.corrections_range D
  have last := finish_run h ff E
  exact (((g.append f).append mul).append inv).append (.one last)

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
