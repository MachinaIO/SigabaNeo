import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillFrame
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillDefs

/-!
# The two trees, preserving the 352-bit accumulator and the loop counter
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

theorem first (a : UInt64) (j x : ℕ) (w : Fin 8) :
    Tree decision_refill_kernel.body (bank (frame a j x) w) subtotal
      [partials,
       pair 75 56 61 (constants 40 41 43),
       pair 95 80 84 (constants 40 41 43),
       pair 115 103 107 (constants 40 41 43),
       pair 134 125 129 (constants 40 41 43)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem second (a : UInt64) (j x : ℕ) :
    Tree decision_refill_kernel.body (bank (frame a j x) 0) result
      [totals,
       pair 193 182 186 (constants 166 167 169),
       pair 212 204 208 (constants 166 167 169)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
