import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Accumulator
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormV
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Dot

/-! # The proposal norm and refinement dot products on resident data -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

def planeData (s : Shape) (B : Bank) (z : ℕ) :=
  Bank.array B 3 (Sum.NormV.plane s z) 4

def norm (s : Shape) (u : Buffers) (B : Bank) :=
  u.save (Sum.NormV.heapImage s (Bank.memory B) (planeData s B 0) (planeData s B 1))

def dot (s : Shape) (u : Buffers) (B : Bank) :=
  let x := Sum.Dot.term s (vectorData s B) (Bank.array B 3 s.drawBytes 4)
  u.save (Word.scatter (Bank.memory B) (Sum.Dot.count s) (Sum.partials s x))

theorem norm_layout (h : Setup s .sample u) :
    Sum.NormV.Layout s (u.base 3) (u.base 3+s.drawBytes) (u.heap B) :=
  ⟨vector h,partials h,fun z hz => limb (z:=2+z) h (by omega) le_rfl⟩

theorem norm_run (h : Setup s .sample u)
    (fit : (Sum.NormV.descriptor s (u.base 3) (u.base 3+s.drawBytes)).Fits SampleOp.sizes)
    (B : Bank) :
    Step u SampleOp.artifact (Sum.NormV.descriptor s (u.base 3) (u.base 3+s.drawBytes))
      B (norm s u B) := by
  let P := Sum.NormV.prog s (u.base 3) (u.base 3+s.drawBytes) (u.heap B)
  have ready := SampleOp.ready fit (h.valid.placed B)
  have start : u.Initial B P.init :=
    Buffers.initial (ℓ:=Sum.NormV.call s (u.base 3) (u.base 3+s.drawBytes) (u.heap B)) rfl _
  let F := fun M => Sum.NormV.heapImage s M (planeData s B 0) (planeData s B 1)
  have data : Sum.NormV.Data s P.init (planeData s B 0) (planeData s B 1) :=
    ⟨start.array (k:=3) (by decide) _ _ _,start.array (k:=3) (by decide) _ _ _⟩
  have run := Sum.NormV.run h.shape (h.valid.placed B) (norm_layout h) ready.admitted data
  have copy : Copies (F P.init) (F (Bank.memory B)) := by
    unfold F Sum.NormV.heapImage Sum.writeArray
    exact start.copies.paint.paint
  exact Step.of_total ready run (copy.left (fun _ _ => rfl))

theorem dot_run (h : Setup s .sample u)
    (fit : (Sum.Dot.descriptor s (u.base 3) (u.base 3+s.drawBytes)).Fits SampleOp.sizes)
    (B : Bank) :
    Step u SampleOp.artifact (Sum.Dot.descriptor s (u.base 3) (u.base 3+s.drawBytes))
      B (dot s u B) := by
  let P := Sum.Dot.prog s (u.base 3) (u.base 3+s.drawBytes) (u.heap B)
  have ready := SampleOp.ready fit (h.valid.placed B)
  have start : u.Initial B P.init :=
    Buffers.initial (ℓ:=Sum.Dot.call s (u.base 3) (u.base 3+s.drawBytes) (u.heap B)) rfl _
  have run := Sum.Dot.run h.shape (h.valid.placed B) ⟨vector h,lower h le_rfl⟩
    (partials h) ready.admitted (read_vector start)
    (start.array (k:=3) (by decide) s.drawBytes 4 _)
  let x := Sum.Dot.term s (vectorData s B) (Bank.array B 3 s.drawBytes 4)
  have copy : Copies (Sum.install (Sum.Dot.count s) x P.init) (Bank.memory B) :=
    start.copies.left (fun _ _ => rfl)
  exact Step.of_total ready run copy.scatter

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
