import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFrame

/-! # Both shuffle trees in the decision kernels -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Warp Pass

set_option maxRecDepth 28672
set_option maxHeartbeats 13500000


theorem Mode.firstTree (m : Mode) (a n j x : ℕ) (w : Fin 8) :
    Path m.code (Pass.bank (m.frame a n j x) w) m.partials m.subtotal 5 := by
  refine path (ss := [
    m.atSite (pair 128 115 119 (constants 99 100 102)) (pair 112 88 92 (constants 72 73 75)),
    m.atSite (pair 148 138 142 (constants 99 100 102)) (pair 132 111 115 (constants 72 73 75)),
    m.atSite (pair 168 161 165 (constants 99 100 102)) (pair 152 134 138 (constants 72 73 75)),
    m.atSite (pair 187 183 187 (constants 99 100 102)) (pair 171 156 160 (constants 72 73 75))]) ?_
  cases m <;> exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem Mode.lastTree (m : Mode) (a n j x : ℕ) :
    Path m.code (Pass.bank (m.finalFrame a n j x) 0) m.totals m.result 3 := by
  refine path (ss := [
    m.atSite (pair 247 241 245 (constants 225 226 228)) (pair 230 213 217 (constants 197 198 200)),
    m.atSite (pair 266 263 267 (constants 225 226 228)) (pair 249 235 239 (constants 197 198 200))]) ?_
  cases m <;> exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
