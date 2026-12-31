import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitFrame

/-!
# All six warp-shuffle trees of the split image norm
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

open PtxSym.Block.Warp

variable (f : Form) (base width : ℕ)

theorem firstWarps (a b : Values) (block : ℕ) (w : Fin 8) :
    Path (program f base width).body (Refill.bank (firstFrame f a b block) w)
      (firstInput f) firstSum 5 := by
  cases f
  · exact ⟨[pair 98 93 97 (constants 77 78 80),
          pair 118 116 120 (constants 77 78 80),
          pair 138 139 143 (constants 77 78 80),
          pair 157 161 165 (constants 77 78 80)],rfl,
       ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩
  · exact ⟨[pair 99 94 98 (constants 78 79 81),
          pair 118 116 120 (constants 78 79 81),
          pair 138 139 143 (constants 78 79 81),
          pair 157 161 165 (constants 78 79 81)],rfl,
       ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩
  · exact ⟨[pair 98 93 97 (constants 78 79 80),
          pair 118 116 120 (constants 78 79 80),
          pair 138 139 143 (constants 78 79 80),
          pair 157 161 165 (constants 78 79 80)],rfl,
       ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem firstGather (a b : Values) (block : ℕ) :
    Path (program f base width).body (Refill.bank (gatherFrame a b block) 0)
      firstLoad firstResult 3 := by
  cases f <;>
    exact ⟨[pair 222 226 230 (constants 210 211 213),
          pair 241 248 252 (constants 210 211 213)],rfl,
       ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem crossWarps (b : Values) (p : UInt64) (w : Fin 8) :
    Path (program f base width).body (Refill.bank (later b p) w)
      crossInput crossSum 5 := by
  cases f <;>
    exact ⟨[pair 302 310 314 (constants 294 295 297),
          pair 322 333 337 (constants 294 295 297),
          pair 342 356 360 (constants 294 295 297),
          pair 361 378 382 (constants 294 295 297)],rfl,
       ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem crossGather (b : Values) (p : UInt64) :
    Path (program f base width).body (Refill.bank (later b p) 0)
      crossLoad crossResult 3 := by
  cases f <;>
    exact ⟨[pair 416 432 436 (constants 416 417 419),
          pair 435 454 458 (constants 416 417 419)],rfl,
       ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem highWarps (b : Values) (p : UInt64) (w : Fin 8) :
    Path (program f base width).body (Refill.bank (later b p) w)
      highInput highSum 5 := by
  cases f <;>
    exact ⟨[pair 483 503 507 (constants 487 488 490),
          pair 503 526 530 (constants 487 488 490),
          pair 523 549 553 (constants 487 488 490),
          pair 542 571 575 (constants 487 488 490)],rfl,
       ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem highGather (b : Values) (p : UInt64) :
    Path (program f base width).body (Refill.bank (later b p) 0)
      highLoad highResult 3 := by
  cases f <;>
    exact ⟨[pair 598 626 630 (constants 610 611 613),
          pair 617 648 652 (constants 610 611 613)],rfl,
       ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
