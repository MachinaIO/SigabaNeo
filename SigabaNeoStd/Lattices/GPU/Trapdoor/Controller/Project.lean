import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.DrawArea
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Lift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PublicLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Finish

/-! # Projection to a public prime or scratch pair and final output writes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

def project (s : Shape) (u : Buffers) (t : Modulus) (B : Bank) :=
  u.save (Word.paint (Bank.memory B) 3 s.drawBytes 8 (fun i => decide (i < s.coords))
    (fun i => Signed.residue t.p (Bank.array B 3 0 8 i)))

def lift (s : Shape) (u : Buffers) (B : Bank) :=
  u.save (Word.scatter (Bank.memory B) s.coords (Lift.edits s (Bank.array B 3 0 8)))

def finish (s : Shape) (u : Buffers) (B : Bank) :=
  let st := Bank.word B 6 s.outStatus 4
  let x := Bank.array B 3 0 8
  let lo := Bank.array B 3 s.drawBytes 4
  let hi := Bank.array B 3 (s.drawBytes+4*(s.stride*s.n)) 4
  u.save (Word.paint (Bank.memory B) 6 0 8 (fun i => decide (i < Finish.length s st))
    (fun i => Finish.value s st (x i) (lo i) (hi i)))

theorem project_run (h : Setup s .sample u) (ht : t.Valid s.n)
    (fit : (PublicLift.descriptor s (u.base 3) (u.base 3+s.drawBytes) t.p).Fits SampleOp.sizes)
    (B : Bank) :
    Step u SampleOp.artifact (PublicLift.descriptor s (u.base 3) (u.base 3+s.drawBytes) t.p)
      B (project s u t B) := by
  let P := PublicLift.prog s (u.base 3) (u.base 3+s.drawBytes) t.p (u.heap B)
  have ready := SampleOp.ready fit (h.valid.placed B)
  have start : u.Initial B P.init :=
    Buffers.initial (ℓ:=PublicLift.call s (u.base 3) (u.base 3+s.drawBytes) t.p (u.heap B)) rfl _
  have region : Region (u.heap B) 3 s.drawBytes 8 s.coords (u.base 3+s.drawBytes) := by
    simpa only [left,ptr,Shape.left,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using
      h.liftWindow.region (B:=B) (n:=s.coords) h.valid (by decide)
        (le_of_eq (by unfold Shape.coords; ring))
  have run := PublicLift.run h.shape (by have := ht.1; omega) ht.2.1 (proposal h le_rfl) region
    (h.valid.placed B) ready.admitted _ (start.array (k:=3) (by decide) 0 8 _)
  exact Step.of_total ready run start.copies.paint

theorem lift_run (h : Setup s .sample u)
    (fit : (Lift.descriptor s (u.base 3) (u.base 3+s.drawBytes)).Fits SampleOp.sizes) (B : Bank) :
    Step u SampleOp.artifact (Lift.descriptor s (u.base 3) (u.base 3+s.drawBytes)) B
      (lift s u B) := by
  let P := Lift.prog s (u.base 3) (u.base 3+s.drawBytes) (u.heap B)
  have ready := SampleOp.ready fit (h.valid.placed B)
  have start : u.Initial B P.init :=
    Buffers.initial (ℓ:=Lift.call s (u.base 3) (u.base 3+s.drawBytes) (u.heap B)) rfl _
  have run := Lift.run h.shape (proposal h le_rfl) (lower h le_rfl) (upper h le_rfl)
    (h.valid.placed B) ready.admitted _ (start.array (k:=3) (by decide) 0 8 _)
  exact Step.of_total ready run start.copies.scatter

theorem finish_run (h : Setup s .sample u)
    (fit : (Finish.descriptor s (u.base 3) (u.base 3+s.drawBytes) (u.base 6)).Fits SampleOp.sizes)
    (B : Bank) :
    Step u SampleOp.artifact (Finish.descriptor s (u.base 3) (u.base 3+s.drawBytes) (u.base 6))
      B (finish s u B) := by
  let P := Finish.prog s (u.base 3) (u.base 3+s.drawBytes) (u.base 6) (u.heap B)
  have ready := SampleOp.ready fit (h.valid.placed B)
  have start : u.Initial B P.init :=
    Buffers.initial (ℓ:=Finish.call s (u.base 3) (u.base 3+s.drawBytes) (u.base 6) (u.heap B)) rfl _
  have run := Finish.run h.shape (proposal h (m_coords s)) (lower h (m_stride s))
    (upper h (m_stride s)) (output h) (out_status h) (h.valid.placed B) ready.admitted
    _ (Bank.array B 3 0 8) (Bank.array B 3 s.drawBytes 4)
    (Bank.array B 3 (s.drawBytes+4*(s.stride*s.n)) 4)
    (start.word (k:=6) (by decide) s.outStatus 4)
    (fun _ => ⟨start.array (k:=3) (by decide) _ _ _,start.array (k:=3) (by decide) _ _ _,
      fun _ => start.array (k:=3) (by decide) _ _ _⟩)
  exact Step.of_total ready run start.copies.paint

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
