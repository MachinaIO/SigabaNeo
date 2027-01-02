import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVFrame

/-! # All six shuffle trees of the runtime norm -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Warp

set_option maxRecDepth 16384
set_option maxHeartbeats 9000000

theorem sqTree (c : ℕ) (a b : ℕ → ℤ) (w : Fin 8) :
    Path norm_v_kernel.body (Pass.bank (firstIn c a b) w) sqStart sqEnd 5 := by
  refine path (ss:=[
    pair 155 139 143 (constants 123 124 126),
    pair 175 162 166 (constants 123 124 126),
    pair 195 185 189 (constants 123 124 126),
    pair 214 207 211 (constants 123 124 126)]) ?_
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem sqTotalTree (c : ℕ) (a b : ℕ → ℤ) :
    Path norm_v_kernel.body (Pass.bank (firstOut c a b) 0) sqTotalStart sqTotalEnd 3 := by
  refine path (ss:=[
    pair 279 272 276 (constants 256 257 259),
    pair 298 294 298 (constants 256 257 259)]) ?_
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem crossTree (c : ℕ) (b : ℕ → ℤ) (w : Fin 8) :
    Path norm_v_kernel.body (Pass.bank (crossIn c b) w) crossStart crossEnd 5 := by
  refine path (ss:=[
    pair 371 367 371 (constants 351 352 354),
    pair 391 390 394 (constants 351 352 354),
    pair 411 413 417 (constants 351 352 354),
    pair 430 435 439 (constants 351 352 354)]) ?_
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem crossTotalTree (c : ℕ) (b : ℕ → ℤ) :
    Path norm_v_kernel.body (Pass.bank (crossOut c b) 0) crossTotalStart crossTotalEnd 3 := by
  refine path (ss:=[
    pair 485 489 493 (constants 473 474 476),
    pair 504 511 515 (constants 473 474 476)]) ?_
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem lastTree (c : ℕ) (w : Fin 8) :
    Path norm_v_kernel.body (Pass.bank (lastIn c) w) lastStart lastEnd 5 := by
  refine path (ss:=[
    pair 566 574 578 (constants 558 559 561),
    pair 586 597 601 (constants 558 559 561),
    pair 606 620 624 (constants 558 559 561),
    pair 625 642 646 (constants 558 559 561)]) ?_
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem lastTotalTree (c : ℕ) :
    Path norm_v_kernel.body (Pass.bank (lastOut c) 0) lastTotalStart lastTotalEnd 3 := by
  refine path (ss:=[
    pair 681 697 701 (constants 681 682 684),
    pair 700 719 723 (constants 681 682 684)]) ?_
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
