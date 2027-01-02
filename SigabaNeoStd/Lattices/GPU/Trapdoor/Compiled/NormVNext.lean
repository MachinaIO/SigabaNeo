import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVPost
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVConsume

/-! # Passing from a block result to the next reduction or the kernel exit -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 5400000

open Pass (liveAt)

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}


variable {c : Fin (count s)} {z : Thread}


theorem nextProduct (h : s.Valid)
    (arg : Args s src dst ((prog s src dst heap).env t) M) (two : s.components = 2)
    (a b : ℕ → ℤ) :
    let P := prog s src dst heap
    Through P t (reads s t.1) blank M (point 332 (restSq t.1 t.2 (a t.2) (b t.2))) M
      (point crossStart.pc (unpackRegs (liveAt crossStart (cross a b t.2) (crossIn t.1 b) t.2))) := by
  rw [crossStart,paired,crossInWire (tile64 h _) t.2.isLt]
  have g : taken (bit (Cmp.ne.on 32 true s.components 2)) = false := by rw [two]; rfl
  refine through (C:=norm_v_kernel.body)
    (path:=.block 4 [.load s.components] (.branch false (.block 11 [] .stop))) rfl ?_
  exact path%[2,Word.load_param arg.components permission [],1,congrArg some g,11,rfl,rfl,
    congrArg some (cross_lo (a t.2) (b t.2)),congrArg some (cross_hi (a t.2) (b t.2)),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem nextSquare (h : s.Valid) (src dst : ℕ) (heap : List Alloc) (t : Lanes s) (b : ℕ → ℤ) :
    let P := prog s src dst heap
    Through P t (reads s t.1) blank M (point 538 (restCross t.1 t.2 (b t.2))) M
      (point lastStart.pc (unpackRegs (liveAt lastStart (sq b t.2) (lastIn t.1) t.2))) := by
  rw [lastStart,paired,lastInWire (tile64 h _) t.2.isLt]
  refine through (C:=norm_v_kernel.body) (path:=.block 5 [] .stop) rfl ?_
  exact path%[5,rfl,rfl,congrArg some (mul_lo (b t.2) (b t.2)),congrArg some (square_hi (b t.2)),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem stopFirst (arg : Args s src dst ((prog s src dst heap).env t) M)
    (one : s.components = 1) {a b : ℤ}
    (live : Live z (point 332 (restSq t.1 t.2 a b))) :
    Retired (prog s src dst heap) t (reads s t.1) blank M z M := by
  have g : taken (bit (Cmp.ne.on 32 true s.components 2)) = true := by rw [one]; rfl
  refine retire (C:=norm_v_kernel.body)
    (path:=.block 4 [.load s.components] (.branch true .exit)) live rfl ?_
  exact path%[2,Word.load_param arg.components permission [],1,congrArg some g,rfl,rfl,rfl]

theorem stopLast (src dst : ℕ) (heap : List Alloc) (live : Live z (point 735 [])) :
    Retired (prog s src dst heap) t (reads s t.1) blank M z M := by
  refine retire (C:=norm_v_kernel.body) (path:=.exit) live rfl ?_
  exact path%[rfl,rfl,rfl]

theorem argsAt (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (t : Lanes s) (f g : ℕ → ℕ) (j : ℕ) :
    let P := prog s src dst heap
    Args s src dst (P.env t) (memoryAt s P.init f g j) := by
  obtain ⟨hs,hd⟩ := ptrs h placed buf
  exact arguments h hs hd t (fun _ x => (fixed (.inl x)).symm)

theorem liveRow (hj : j < passes s) (t : Lanes s) {x : ℤ}
    (lead : t.2.val = 0 → x = Reduction.block (row s f g j t.1)) (e : t.2.val = 0) :
    signedPair (memoryAt s M f g j) 3 (location s (s.tiles*j+t.1.val)) x := by
  rw [lead e]
  exact posted hj t.1

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
