import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillFrame
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillKernel

/-!
# The two trees, preserving the 352-bit accumulator and the loop counter
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

open PtxSym.Block.Warp

theorem first (σ : Pass) (base n : ℕ) (a : UInt64) (j x : ℕ) (w : Fin 8) :
    Tree (σ.kernel base n).body (bank (σ.frame a j x) w) (subtotal σ)
      [partials σ,
       pair (σ.pc 75) (σ.reg 56) (σ.reg 61)
         (constants (σ.reg 40) (σ.reg 41) (σ.reg 43)),
       pair (σ.pc 95) (σ.reg 80) (σ.reg 84)
         (constants (σ.reg 40) (σ.reg 41) (σ.reg 43)),
       pair (σ.pc 115) (σ.reg 103) (σ.reg 107)
         (constants (σ.reg 40) (σ.reg 41) (σ.reg 43)),
       pair (σ.pc 134) (σ.reg 125) (σ.reg 129)
         (constants (σ.reg 40) (σ.reg 41) (σ.reg 43))] := by
  passes σ <;>
    exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem second (σ : Pass) (base n : ℕ) (a : UInt64) (j x : ℕ) :
    Tree (σ.kernel base n).body (bank (σ.frame a j x) 0) (result σ)
      [totals σ,
       pair (σ.pc 193) (σ.reg 182) (σ.reg 186)
         (constants (σ.reg 166) (σ.reg 167) (σ.reg 169)),
       pair (σ.pc 212) (σ.reg 204) (σ.reg 208)
         (constants (σ.reg 166) (σ.reg 167) (σ.reg 169))] := by
  passes σ <;> exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
