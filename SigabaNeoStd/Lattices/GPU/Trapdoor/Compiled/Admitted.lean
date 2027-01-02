import SigabaNeoStd.GPU.PTX.Block.Replay
import SigabaNeoStd.GPU.PTX.Block.Segment
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Placement
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Supported

/-! Admission of the exact decoded kernels for every launch made by the
controllers. There is no parameter-specific code or entry selection here. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym.Block SigabaNeo.Hardware.PTX Lachesis.Front

set_option maxRecDepth 500000
set_option maxHeartbeats 2000000

theorem Shared.ordinary (op : Shared) : Ordinary op.decoded := by
  cases op <;> exact ⟨fun _ => rfl,rfl,rfl⟩

theorem KeyOp.ordinary (op : KeyOp) : Ordinary op.decoded := by
  cases op with
  | common e => exact e.ordinary
  | _ => exact ⟨fun _ => rfl,rfl,rfl⟩

theorem SampleOp.ordinary (op : SampleOp) : Ordinary op.decoded := by
  cases op with
  | common e => exact e.ordinary
  | _ => exact ⟨fun _ => rfl,rfl,rfl⟩

variable {s : Shape} {a : Addresses} {heap : List Alloc}

structure Ready {κ : Type} (image : κ → SigabaNeo.Hardware.Artifact) (decode : κ → KDecoded)
    (j : Launch κ) (heap : List Alloc) : Prop where
  decoded : decodeEntry (image j.op) = some (decode j.op)
  grid : 0 < (j.native heap).nctas
  block : 0 < (j.native heap).nthreads
  admitted : (j.native heap).Admits (decode j.op)
  covered : Eval.Supported ((j.native heap).prog (decode j.op))

theorem KeyOp.ready {j : Launch KeyOp} (h : j.Fits KeyOp.sizes) (hp : Placed heap) :
    Ready KeyOp.artifact KeyOp.decoded j heap :=
  ⟨j.op.decode,
    Nat.mul_pos (Nat.mul_pos h.grid.1.1 h.grid.2.1.1) h.grid.2.2.1,
    Nat.mul_pos (Nat.mul_pos h.block.1.1 h.block.2.1.1) h.block.2.2.1.1,
    h.admits j.op.abi j.op.ordinary hp,j.op.supported _⟩

theorem SampleOp.ready {j : Launch SampleOp} (h : j.Fits SampleOp.sizes) (hp : Placed heap) :
    Ready SampleOp.artifact SampleOp.decoded j heap :=
  ⟨j.op.decode,
    Nat.mul_pos (Nat.mul_pos h.grid.1.1 h.grid.2.1.1) h.grid.2.2.1,
    Nat.mul_pos (Nat.mul_pos h.block.1.1 h.block.2.1.1) h.block.2.2.1.1,
    h.admits j.op.abi j.op.ordinary hp,j.op.supported _⟩

theorem Ready.resident {κ : Type} {im : κ → SigabaNeo.Hardware.Artifact}
    {d : κ → KDecoded} {j : Launch κ} {after : Contents heap} {n : ℕ}
    {m : PtxSym.Mem} (h : Ready im d j heap)
    (run : Total ((j.native heap).prog (d j.op)) n
      (fun x => Ended ((j.native heap).prog (d j.op)) x ∧ x.mem = m)
      (initial ((j.native heap).prog (d j.op))))
    (bytes : Contents.Handoff after m) : Resident (im j.op) (j.native heap) n after :=
  ⟨_,h.decoded,h.grid,h.block,h.admitted,
    run.mono fun _ e => ⟨e.1,e.2.symm ▸ bytes⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
