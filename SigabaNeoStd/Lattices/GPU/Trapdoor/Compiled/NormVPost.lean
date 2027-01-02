import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVTests
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVDispatch

/-! # The three conditional partial sums of the vector norm -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 6800000

open Pass (liveAt)

def restSq (c i : ℕ) (a b : ℤ) : Bindings :=
  [(324,noPost i),(239,skipStore i),(243,storeAt i),(246,loadAt i),(247,noTree i),
   (7,c),(32,lo a),(81,hi a),(82,lo b),(83,hi b),(2,i)]

def restCross (c i : ℕ) (b : ℤ) : Bindings :=
  [(239,skipStore i),(243,storeAt i),(246,loadAt i),(247,noTree i),
   (324,noPost i),(7,c),(82,lo b),(83,hi b),(2,i)]

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}


theorem flag (h : i < 256) : bit (Cmp.ne.on 32 true i 0) = noPost i := by
  have e := follower h
  rw [taken_bit] at e
  exact congrArg bit e

theorem postSq (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel)
    (arg : Args s src dst ((prog s src dst heap).env t) M)
    (hj : 0 < passes s) (a b : ℕ → ℤ) (x : ℤ)
    (out : t.2.val = 0 → signedPair N 3 (location s (s.tiles*0+t.1.val)) x)
    {z : Thread} (hz : Abs z sqTotalEnd.pc (liveAt sqTotalEnd x (firstOut t.1 a b) t.2)) :
    let P := prog s src dst heap
    ∃ u, Lane P t (reads s t.1) M N z u (writes s 0 t) ∧
      Live u (point 332 (restSq t.1 t.2 (a t.2) (b t.2))) := by
  let P := prog s src dst heap
  let start := point sqTotalEnd.pc (unpackRegs (liveAt sqTotalEnd x (firstOut t.1 a b) t.2))
  let rest : Bindings := restSq t.1 t.2 (a t.2) (b t.2)
  have live : Live z start := wire.mpr hz
  by_cases lead : t.2.val = 0
  · let rs := (333,address s dst 0 t.1)::(248,lo x)::(249,hi x)::rest
    have take : Through P t (reads s t.1) blank M start M (point 330 rs) := by
      unfold start
      rw [sqTotalEnd,paired,firstOutWire (tile64 h _) t.2.isLt]
      have addr := outAddr (j:=0) (c:=t.1.val) (buf.part.bounds placed (row_lt hj t.1))
      have g := (follower t.2.isLt).trans (decide_eq_false (not_not.mpr lead))
      refine through (C:=norm_v_kernel.body) (path:=.block 2 [] (.branch false
        (.block 9 [.load dst,.load s.n,.load s.stride] .stop))) rfl ?_
      exact path%[2,congrArg some g,Word.load_param arg.dst permission [],2,
        Word.load_param arg.n permission [],Word.load_param arg.stride permission [],4,
        rfl,rfl,congrArg some addr,rfl,rfl,congrArg some (flag t.2.isLt),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    exact putTotal (rs:=rest) (p:=333) (r:=248) (q:=249) placed buf adm hj lead (out lead)
      take rfl rfl rfl rfl rfl rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,True.intro⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩ live
  · have skip : Through P t (reads s t.1) blank M start M (point 332 rest) := by
      unfold start
      rw [sqTotalEnd,paired,firstOutWire (tile64 h _) t.2.isLt]
      refine through (C:=norm_v_kernel.body) (path:=.block 2 [] (.branch true .stop)) rfl ?_
      exact path%[2,congrArg some ((follower t.2.isLt).trans (decide_eq_true lead)),
        rfl,rfl,congrArg some (flag t.2.isLt),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    rw [writes,leader,ite_eq_right lead]
    exact skip.receive live N

theorem postCross (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel)
    (arg : Args s src dst ((prog s src dst heap).env t) M)
    (hj : 1 < passes s) (b : ℕ → ℤ) (x : ℤ)
    (out : t.2.val = 0 → signedPair N 3 (location s (s.tiles*1+t.1.val)) x)
    {z : Thread} (hz : Abs z crossTotalEnd.pc (liveAt crossTotalEnd x (crossOut t.1 b) t.2)) :
    let P := prog s src dst heap
    ∃ u, Lane P t (reads s t.1) M N z u (writes s 1 t) ∧
      Live u (point 538 (restCross t.1 t.2 (b t.2))) := by
  let P := prog s src dst heap
  let start := point crossTotalEnd.pc (unpackRegs (liveAt crossTotalEnd x (crossOut t.1 b) t.2))
  let rest : Bindings := restCross t.1 t.2 (b t.2)
  have live : Live z start := wire.mpr hz
  by_cases lead : t.2.val = 0
  · let rs := (550,address s dst 1 t.1)::(465,lo x)::(466,hi x)::rest
    have take : Through P t (reads s t.1) blank M start M (point 536 rs) := by
      unfold start
      rw [crossTotalEnd,paired,crossOutWire (tile64 h _) t.2.isLt]
      have addr := outAddr (j:=1) (c:=t.1.val) (buf.part.bounds placed (row_lt hj t.1))
      dsimp only at addr
      rw [Nat.mul_one,Nat.mod_eq_of_lt (show s.tiles < 2^64 by have := h.tiles_range; omega)] at addr
      have g := (test_post (i:=t.2.val)).trans (decide_eq_false (not_not.mpr lead))
      refine through (C:=norm_v_kernel.body) (path:=.branch false
        (.block 11 [.load dst,.load s.n,.load s.stride,.load s.tiles] .stop)) rfl ?_
      exact path%[congrArg some g,Word.load_param arg.dst permission [],2,
        Word.load_param arg.n permission [],Word.load_param arg.stride permission [],1,
        Word.load_param arg.tiles permission [],4,
        rfl,rfl,congrArg some addr,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    exact putTotal (rs:=rest) (p:=550) (r:=465) (q:=466) placed buf adm hj lead (out lead)
      take rfl rfl rfl rfl rfl rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      True.intro⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩ live
  · have skip : Through P t (reads s t.1) blank M start M (point 538 rest) := by
      unfold start
      rw [crossTotalEnd,paired,crossOutWire (tile64 h _) t.2.isLt]
      refine through (C:=norm_v_kernel.body) (path:=.branch true .stop) rfl ?_
      exact path%[congrArg some ((test_post (i:=t.2.val)).trans (decide_eq_true lead)),
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    rw [writes,leader,ite_eq_right lead]
    exact skip.receive live N

theorem postLast (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel)
    (arg : Args s src dst ((prog s src dst heap).env t) M)
    (hj : 2 < passes s) (x : ℤ)
    (out : t.2.val = 0 → signedPair N 3 (location s (s.tiles*2+t.1.val)) x)
    {z : Thread} (hz : Abs z lastTotalEnd.pc (liveAt lastTotalEnd x (lastOut t.1) t.2)) :
    let P := prog s src dst heap
    ∃ u, Lane P t (reads s t.1) M N z u (writes s 2 t) ∧
      Live u (point 735 []) := by
  let P := prog s src dst heap
  let start := point lastTotalEnd.pc (unpackRegs (liveAt lastTotalEnd x (lastOut t.1) t.2))
  let rest : Bindings := []
  have live : Live z start := wire.mpr hz
  by_cases lead : t.2.val = 0
  · let rs := (759,address s dst 2 t.1)::(673,lo x)::(674,hi x)::rest
    have take : Through P t (reads s t.1) blank M start M (point 733 rs) := by
      unfold start
      rw [lastTotalEnd,paired,lastOutWire (tile64 h _)]
      have addr := outAddr (j:=2) (c:=t.1.val) (buf.part.bounds placed (row_lt hj t.1))
      dsimp only at addr
      rw [show s.tiles*2 = s.tiles <<< 1 by rw [Nat.shiftLeft_eq]] at addr
      have g := (test_post (i:=t.2.val)).trans (decide_eq_false (not_not.mpr lead))
      refine through (C:=norm_v_kernel.body) (path:=.branch false
        (.block 12 [.load dst,.load s.n,.load s.stride,.load s.tiles] .stop)) rfl ?_
      exact path%[congrArg some g,Word.load_param arg.dst permission [],2,
        Word.load_param arg.n permission [],Word.load_param arg.stride permission [],1,
        Word.load_param arg.tiles permission [],5,
        rfl,rfl,congrArg some addr,rfl,rfl,True.intro]
    exact putTotal (rs:=rest) (p:=759) (r:=673) (q:=674) placed buf adm hj lead (out lead)
      take rfl rfl rfl rfl rfl rfl ⟨rfl,rfl,rfl,True.intro⟩ True.intro live
  · have skip : Through P t (reads s t.1) blank M start M (point 735 rest) := by
      unfold start
      rw [lastTotalEnd,paired,lastOutWire (tile64 h _)]
      refine through (C:=norm_v_kernel.body) (path:=.branch true .stop) rfl ?_
      exact path%[congrArg some ((test_post (i:=t.2.val)).trans (decide_eq_true lead)),
        rfl,rfl,True.intro]
    rw [writes,leader,ite_eq_right lead]
    exact skip.receive live N

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
