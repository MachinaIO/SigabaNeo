import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarCoin
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCalls
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSites

/-!
# The three compiled coin blocks in white and gadget

Each certificate compares all nineteen decoded instructions of a site with
the shared program. The block starts where the copy of the returned cutoff
words ends and stops at the first instruction of the coin comparison.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Coin
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 2171 to 2189 of `white_kernel`, ending at the comparison at 2190. -/
def white : Site := ⟨2171,257⟩

theorem white_code : Code white white_kernel.body := rfl

/-- PCs 2437 to 2455 of `gadget_kernel`, ending at the comparison at 2456. -/
def gadgetA : Site := ⟨2437,478⟩

theorem gadgetA_code : Code gadgetA gadget_kernel.body := rfl

/-- PCs 4900 to 4918 of `gadget_kernel`, ending at the comparison at 4919. -/
def gadgetB : Site := ⟨4900,2688⟩

theorem gadgetB_code : Code gadgetB gadget_kernel.body := rfl

/-! ## The preceding cutoff calls -/

theorem white_after : After white Cutoff.whiteCall := ⟨rfl,rfl⟩

theorem gadgetA_after : After gadgetA Cutoff.gadget0Call := ⟨rfl,rfl⟩

theorem gadgetB_after : After gadgetB Cutoff.gadget1Call := ⟨rfl,rfl⟩

/-! ## Registers -/

/-- The prefix, the tie words, the two array addresses, the returned words,
the range of temporaries and the final PC. -/
theorem white_registers :
    white.pre = 257 ∧ white.a = 647 ∧ white.b = 648 ∧ white.d = 649 ∧
    white.thr = 349 ∧ white.coin = 350 ∧
    (List.range 6).map white.out = [1993,1994,1995,1996,1997,1998] ∧
    white.temp 0 = 1999 ∧ white.temp 6 = 2005 ∧ white.stop = 2190 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetA_registers :
    gadgetA.pre = 478 ∧ gadgetA.a = 868 ∧ gadgetA.b = 869 ∧ gadgetA.d = 870 ∧
    gadgetA.thr = 570 ∧ gadgetA.coin = 571 ∧
    (List.range 6).map gadgetA.out = [2214,2215,2216,2217,2218,2219] ∧
    gadgetA.temp 0 = 2220 ∧ gadgetA.temp 6 = 2226 ∧ gadgetA.stop = 2456 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetB_registers :
    gadgetB.pre = 2688 ∧ gadgetB.a = 3078 ∧ gadgetB.b = 3079 ∧ gadgetB.d = 3080 ∧
    gadgetB.thr = 2780 ∧ gadgetB.coin = 2781 ∧
    (List.range 6).map gadgetB.out = [4424,4425,4426,4427,4428,4429] ∧
    gadgetB.temp 0 = 4430 ∧ gadgetB.temp 6 = 4436 ∧ gadgetB.stop = 4919 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## The following comparisons -/

/-- The comparison starts where the block stops. Its left array is the coin
and its right array the threshold. Both addresses are kept by the block. -/
theorem white_next : white.stop = Lex.whiteCoin.pc ∧ white.coin = Lex.whiteCoin.left ∧
    white.thr = Lex.whiteCoin.right ∧ white.Kept white.coin ∧ white.Kept white.thr :=
  ⟨rfl,rfl,rfl,.inl (by decide),.inl (by decide)⟩

theorem gadgetA_next : gadgetA.stop = Lex.gadgetCoinA.pc ∧
    gadgetA.coin = Lex.gadgetCoinA.left ∧ gadgetA.thr = Lex.gadgetCoinA.right ∧
    gadgetA.Kept gadgetA.coin ∧ gadgetA.Kept gadgetA.thr :=
  ⟨rfl,rfl,rfl,.inl (by decide),.inl (by decide)⟩

theorem gadgetB_next : gadgetB.stop = Lex.gadgetCoinB.pc ∧
    gadgetB.coin = Lex.gadgetCoinB.left ∧ gadgetB.thr = Lex.gadgetCoinB.right ∧
    gadgetB.Kept gadgetB.coin ∧ gadgetB.Kept gadgetB.thr :=
  ⟨rfl,rfl,rfl,.inl (by decide),.inl (by decide)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Coin
