import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.DrawArea
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.White

/-! # Sampling a full proposal from the current tape -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

def whitePlan (s : Shape) (u : Buffers) : Compiled.White.Plan :=
  ⟨s,u.base 4,u.base 3⟩

def white (s : Shape) (u : Buffers) (B : Bank) :=
  u.save ((whitePlan s u).image (Bank.tape B) (Bank.word B 3 s.drawStatus 4) (Bank.memory B))

theorem white_run (h : Setup s .sample u)
    (fit : (whitePlan s u).descriptor.Fits SampleOp.sizes) (B : Bank) :
    Step u SampleOp.artifact (whitePlan s u).descriptor B (white s u B) := by
  let p := whitePlan s u
  let M := (p.prog (u.heap B)).init
  let τ := Bank.tape B
  let seed := Bank.word B 3 s.drawStatus 4
  have ready := SampleOp.ready fit (h.valid.placed B)
  have start : u.Initial B M := Buffers.initial (ℓ:=p.call (u.heap B)) rfl _
  have input : Compiled.White.Input p (u.heap B) τ M :=
    ⟨h.shape,h.valid.placed B,⟨h.whiteTape.region h.valid (by decide) le_rfl,
      proposal h le_rfl,draw_status h⟩,ready.admitted,fun _ _ => rfl,start.tape 0 _⟩
  obtain ⟨N,eq,run⟩ := Compiled.White.Plan.run (n:=1) input
    (start.word (k:=3) (by decide) s.drawStatus 4) (by decide)
  have copy : Copies (p.image τ seed M) (p.image τ seed (Bank.memory B)) :=
    start.copies.paint.put
  exact Step.of_total ready run (copy.left (fun k j => eq (.heap k j) (by simp [Depot.Private])))

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
