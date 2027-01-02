import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Images
import SigabaNeoStd.GPU.PTX.Block.Advance

/-! The scheduler covers every instruction in each of the two launch sequences,
including called device functions. The check depends only on the decoded
program. Arguments, memory, architecture and grid sizes are left open. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

open PtxSym.Block Lachesis.Front

set_option maxRecDepth 500000
set_option maxHeartbeats 4000000

theorem Shared.covered (op : Shared) : op.decoded.body.all Eval.covers = true := by
  cases op <;> rfl

theorem Shared.supported (op : Shared) (ℓ : KLaunch) : Eval.Supported (ℓ.prog op.decoded) :=
  Eval.supported_launch ℓ _ op.covered

theorem KeyOp.covered (op : KeyOp) : op.decoded.body.all Eval.covers = true := by
  cases op with
  | common e => exact e.covered
  | _ => rfl

theorem KeyOp.supported (op : KeyOp) (ℓ : KLaunch) : Eval.Supported (ℓ.prog op.decoded) :=
  Eval.supported_launch ℓ _ op.covered

theorem SampleOp.covered (op : SampleOp) : op.decoded.body.all Eval.covers = true := by
  cases op with
  | common e => exact e.covered
  | _ => rfl

theorem SampleOp.supported (op : SampleOp) (ℓ : KLaunch) : Eval.Supported (ℓ.prog op.decoded) :=
  Eval.supported_launch ℓ _ op.covered

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
