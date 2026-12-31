import SigabaNeoStd.Lattices.GPU.Trapdoor.Layout

/-!
# Word offsets in the CUDA key

Each of the four twiddle tables contains 2050 64-bit words. Public, secret
and Gram buffers use 32-bit words. The 64-bit row bound precedes the status.
The formulas below count from the start of Key in units of 32 bits.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.KeyLayout
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev shortCount (w : ℕ) := w*136*1024
abbrev secretLo (w : ℕ) := 4*2050*2 + (136+w)*1024
abbrev secretHi (w : ℕ) := secretLo w + shortCount w
abbrev gramLo (w : ℕ) := secretHi w + shortCount w
abbrev gramHi (w : ℕ) := gramLo w + w*w*1024
abbrev flagIndex (w : ℕ) := gramHi w + w*w*1024 + 2
abbrev uniformBlocks (w : ℕ) := 544 + 544*w

/-- Linear forms for the launch bounds and the immediate operands in PTX. -/
theorem offsets (w : ℕ) :
    secretLo w = 155664 + 1024*w ∧ secretHi w = 155664 + 140288*w ∧
    flagIndex w = 155666 + 279552*w + 2048*(w*w) ∧ shortCount w = 139264*w ∧
    Layout.keyWords w = 696320 + 417792*w ∧ uniformBlocks w = 544 + 544*w := by
  unfold flagIndex gramHi gramLo secretHi secretLo shortCount Layout.keyWords uniformBlocks
  exact ⟨by omega,by omega,by omega,by omega,by omega,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.KeyLayout
