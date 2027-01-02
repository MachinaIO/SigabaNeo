import SigabaNeoStd.GPU.Staged.Controller
import SigabaNeoStd.Circuit.Ops.Blocks

/-! Fixed host-side routing operations. These describe layout, framing
and public constants. They contribute no launches to a device plan. -/
namespace SigabaNeo.Hardware.Staged
open SigabaNeo.Circuit
set_option autoImplicit false

def wiring {images : List Artifact} : List (Entry images) :=
  [Ops.Const,Ops.Pack,Ops.Unpack,Ops.Frame,Ops.Field,Ops.RotBlocks].map fun d =>
    { component := d
      execute := fun ps xs cs => .pure (d.meaning ps xs cs)
      correct := fun _ _ _ => Checked.value_pure _ }

end SigabaNeo.Hardware.Staged
