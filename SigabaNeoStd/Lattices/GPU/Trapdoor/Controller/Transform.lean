import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Separate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tiled

/-! # Execution of every transform launch of either controller -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Fourier

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Transform

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {q : Fourier} {u : Buffers} {i r : ℕ} {B : Bank}

namespace Part

private theorem blockedReady (p : Ntt.Plan) (inv : Bool) (v : u.Valid)
    (fit : (p.blocked inv).Fits Shared.sizes) (B : Bank) :
    Ready Shared.artifact (fun _ => Ntt.Plan.kernel inv) (p.blocked inv) (u.heap B) := by
  have h := readyShared fit v B
  cases inv <;> exact ⟨h.decoded,h.grid,h.block,h.admitted,h.covered⟩

theorem ordinary (h : q.Part u i r) (ht : ¬q.tiled)
    (fit : (q.descriptor u i r).Fits Shared.sizes) (B : Bank) :
    Step u Shared.artifact (q.descriptor u i r) B (q.execute u i r B) := by
  rw [descriptor,ite_eq_right ht] at fit ⊢
  let p := q.plan u i r
  let ds := q.job i r B
  have ready := readyShared fit h.setup.valid B
  have data : u.Initial B (p.prog (u.heap B)).init :=
    Buffers.initial (ℓ:=p.call (u.heap B)) rfl _
  have run := Ntt.run (ds:=ds) (numOut:=1) h.valid (h.setup.valid.placed _) h.separate
    h.layout (fun c => h.allowed _ (h.zlt c)) ready.admitted (h.data data)
  refine Step.of_total ready run ?_
  have eq : q.image i r B = Ntt.result p ds (Bank.memory B) := by
    simp only [image,compute,ht,ite_false,Ntt.result,p,ds,Ntt.Plan.count,Ntt.Plan.n,plan,limbs_length]
  rw [eq]
  exact data.copies.scatter

theorem tiled (h : q.Part u i r) (ht : q.tiled)
    (fit : (q.descriptor u i r).Fits Shared.sizes) (B : Bank) :
    Step u Shared.artifact (q.descriptor u i r) B (q.execute u i r B) := by
  rw [descriptor,ite_eq_left ht] at fit ⊢
  let p := q.plan u i r
  let ds := q.job i r B
  have ready := blockedReady p q.inv h.setup.valid fit B
  let P := p.fast q.inv (u.heap B)
  have data : u.Initial B P.init := Buffers.initial (ℓ:=p.native q.inv (u.heap B)) rfl _
  obtain ⟨a,run⟩ := Ntt.Blocked.run (ds:=ds) (numOut:=1) (h.block ht)
    (h.setup.valid.placed _) h.separate h.layout (fun c => h.allowed _ (h.zlt c))
    ready.admitted (h.data data)
  refine Step.of_total ready run ?_
  have eq : q.image i r B = Word.scatter (Bank.memory B) p.count (fun c =>
      (ds c).output.edits p.w p.n (Tile.result (ds c).toRow p.n q.inv)) := by
    simp only [image,compute,ht,ite_true,p,ds,Ntt.Plan.count,Ntt.Plan.n,plan,limbs_length]
  rw [eq]
  have base : Copies (Ntt.Blocked.scratch p ds a P.init) (Bank.memory B) :=
    data.copies.left (fun _ _ => rfl)
  exact base.scatter

end Part

namespace Valid

theorem runs (h : q.Valid u) (B : Bank) :
    Runs u Shared.artifact (q.calls u id) B (q.apply u B) := by
  have fit : Launch.All Shared.sizes (q.calls u id) :=
    Launch.transform_fits h.setup.shape (fun _ => rfl) _ _ _ _ _ _
      (by rw [limbs_length]; exact h.batch) h.rows
  rw [← records] at fit ⊢
  apply runChunks fit
  intro i r le pos hi f
  have part : q.Part u i r := ⟨h,le,pos,hi⟩
  by_cases ht : q.tiled
  · exact part.tiled ht f
  · exact part.ordinary ht f

theorem keyRuns (h : q.Valid u) (B : Bank) :
    Runs u KeyOp.artifact (q.calls u KeyOp.common) B (q.apply u B) := by
  rw [← labels]
  exact (h.runs B).reindex _ (fun _ => rfl)

theorem sampleRuns (h : q.Valid u) (B : Bank) :
    Runs u SampleOp.artifact (q.calls u SampleOp.common) B (q.apply u B) := by
  rw [← labels]
  exact (h.runs B).reindex _ (fun _ => rfl)

end Valid

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Fourier
