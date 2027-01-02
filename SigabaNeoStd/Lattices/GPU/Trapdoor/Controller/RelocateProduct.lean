import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Matrix

/-! # Matrix results are functions of logical spans and stored words -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

namespace Multiply

variable (q : Multiply) (u v : Buffers)

theorem image_base (i r : ℕ) (B : Bank) : q.image u i r B = q.image v i r B := by
  simp only [image,job,Operand.view,Product.Plan.extent,Product.Plan.blocks,plan]
  rfl

theorem execute_base (size : u.size = v.size) : q.execute u = q.execute v := by
  funext i r B
  rw [execute,execute,q.image_base u v]
  unfold Buffers.save
  rw [size]

theorem apply_base (size : u.size = v.size) : q.apply u = q.apply v := by
  rw [apply,apply,q.execute_base u v size]

end Multiply

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
