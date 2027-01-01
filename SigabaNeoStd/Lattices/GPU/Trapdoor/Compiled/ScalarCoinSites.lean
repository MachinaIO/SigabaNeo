import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarCoin
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCalls
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSites

/-!
# Coin block in the white sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Coin
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 2171 to 2189 of `white_kernel`, ending at the comparison at 2190. -/
def white : Site := ⟨2171,257⟩

theorem white_code : Code white white_kernel.body := rfl

/-! ## The preceding cutoff calls -/

theorem white_after : After white Cutoff.whiteCall := ⟨rfl,rfl⟩

/-! ## Registers -/

/-- The prefix, the tie words, the two array addresses, the returned words,
the range of temporaries and the final PC. -/
theorem white_registers :
    white.pre = 257 ∧ white.a = 647 ∧ white.b = 648 ∧ white.d = 649 ∧
    white.thr = 349 ∧ white.coin = 350 ∧
    (List.range 6).map white.out = [1993,1994,1995,1996,1997,1998] ∧
    white.temp 0 = 1999 ∧ white.temp 6 = 2005 ∧ white.stop = 2190 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## The following comparisons -/

/-- The comparison starts where the block stops. Its left array is the coin
and its right array the threshold. Both addresses are kept by the block. -/
theorem white_next : white.stop = Lex.whiteCoin.pc ∧ white.coin = Lex.whiteCoin.left ∧
    white.thr = Lex.whiteCoin.right ∧ white.Kept white.coin ∧ white.Kept white.thr :=
  ⟨rfl,rfl,rfl,.inl (by decide),.inl (by decide)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Coin
