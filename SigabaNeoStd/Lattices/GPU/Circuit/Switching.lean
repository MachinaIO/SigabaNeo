import SigabaNeoStd.Lattices.GPU.Circuit.Switching.Interface
import SigabaNeoStd.Lattices.GPU.Decode.TableModUp
import SigabaNeoStd.Lattices.GPU.Decode.TableModDown

namespace SigabaNeo.Lattices.GPU.Switching
open Fixed Hardware PtxSym PtxSym.Block
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000


/-! # Cooperative RNS conversions

Each public theorem ties the typed circuit to the exact decoded entry.
The same certificate covers the alias registered by upstream for a unary
block switch, specialized to the branch without a base addition. -/

theorem rnsModUp_correct {e : ℕ} (p : Dimensions (.up e)) (h : p.Fits) :
    (rnsModUpGPU p).Correct (rnsModUp p) .interleaved :=
  up_correct p tableModUp_ptx_decoded h

theorem rnsModDown_correct {add : Bool} (p : Dimensions (.down add)) (h : p.Fits) :
    (rnsModDownGPU p).Correct (rnsModDown p) .interleaved :=
  down_correct p tableModDown_ptx_decoded h

theorem rnsModUpUnary_correct {e : ℕ} (p : Param (.up e)) (h : p.Fits) :
    (rnsModUpUnaryGPU p).Correct (rnsModUpUnary p) .interleaved :=
  unary_correct _ tableModUp_ptx_decoded h

theorem blockModSwitch_correct (p : Param (.down false)) (h : p.Fits) :
    (blockModSwitchGPU p).Correct (blockModSwitch p) .interleaved :=
  unary_correct _ tableModDown_ptx_decoded h

theorem rnsModDownUnary_correct (p : Param (.down false)) (h : p.Fits) :
    (rnsModDownUnaryGPU p).Correct (rnsModDownUnary p) .interleaved :=
  blockModSwitch_correct p h

end SigabaNeo.Lattices.GPU.Switching
