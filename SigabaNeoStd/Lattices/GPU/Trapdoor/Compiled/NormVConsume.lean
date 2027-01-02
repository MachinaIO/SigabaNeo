import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVRead
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVTrees

/-! # Reduction of the eight warp totals by the first warp of each block -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Pass (Saved liveAt)


set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

variable {n : ℕ} {P : Machine (CTA n)} {c : Fin n} {t : CTA n} {M N : Mem}
  {x : ℕ → ℤ}

theorem readSq (dev : Device P norm_v_kernel.body) (hc : c.val < 2^64)
    {z : State (CTA n)} (snap : Snapshot c x z.mem) (a b : ℕ → ℤ)
    (state : At c z 244 (fun t => Pass.list (firstSync c.val a b) t.2.val)) :
    Pass.Ready P c z (area c) (Pass.Reduced sqTotalEnd x (firstOut c.val a b)) := by
  refine Pass.consume (σ:=Pass.list (firstSync c.val a b)) state dev rfl rfl
    (sqTotalTree c.val a b) ?_ ?_
  · intro t ht hw s hs
    let i := t.2.val
    have h := t.2.isLt
    let v := Reduction.totals x i
    have go : Through P t (area c) blank z.mem
        (point 244 (unpackRegs (Pass.list (firstSync c.val a b) i))) z.mem
        (point sqTotalStart.pc (unpackRegs (liveAt sqTotalStart v (firstOut c.val a b) i))) := by
      rw [sqTotalStart,paired,firstSyncWire hc h,firstOutWire hc h]
      have g := ((taken_bit _).trans (greater h (by decide : 31 < 256))).trans (decide_eq_false (by omega : ¬31 < i))
      by_cases lt : i < 8
      · have e := (readBranch h).trans (decide_eq_false (by omega))
        have data := readTotal dev ht snap lt
        rw [← load_eq h] at data
        refine through (C:=norm_v_kernel.body)
          (path:=.block 5 [] (.branch false (.block 4 [] (.branch false
            (.block 1 [.vector [lo v,hi v]] .stop))))) (dev.code t) ?_
        exact path%[5,congrArg some g,4,congrArg some e,rfl,data,
          rfl,rfl,rfl,rfl,
          rfl,rfl,congrArg some (load_eq h),congrArg some (congrArg bit (greater h (by decide : 31 < 256))),rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
      · have e := (readBranch h).trans (decide_eq_true (by omega))
        have zero : v = 0 := by unfold v Reduction.totals; rw [ite_eq_right lt]
        rw [zero]
        refine through (C:=norm_v_kernel.body)
          (path:=.block 5 [] (.branch false (.block 4 [] (.branch true .stop)))) (dev.code t) ?_
        exact path%[5,congrArg some g,4,congrArg some e,rfl,rfl,rfl,rfl,
          rfl,rfl,congrArg some (load_eq h),congrArg some (congrArg bit (greater h (by decide : 31 < 256))),rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    obtain ⟨_,go',hy⟩ := go.receive (wire.mpr hs) z.mem
    exact ⟨_,go',wire.mp hy⟩
  · intro t _ hw s hs
    let i := t.2.val
    have h := t.2.isLt
    have go : Through P t blank blank z.mem
        (point 244 (unpackRegs (Pass.list (firstSync c.val a b) i))) z.mem
        (point sqTotalEnd.pc (unpackRegs (liveAt sqTotalEnd 0 (firstOut c.val a b) i))) := by
      rw [sqTotalEnd,paired,firstSyncWire hc h,firstOutWire hc h]
      have g := ((taken_bit _).trans (greater h (by decide : 31 < 256))).trans (decide_eq_true (by omega : 31 < i))
      refine through (C:=norm_v_kernel.body)
        (path:=.block 5 [] (.branch true .stop)) (dev.code t) ?_
      exact path%[5,congrArg some g,rfl,rfl,rfl,rfl,
          rfl,rfl,congrArg some (load_eq h),congrArg some (congrArg bit (greater h (by decide : 31 < 256))),rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    obtain ⟨_,go',hy⟩ := go.receive (wire.mpr hs) z.mem
    exact ⟨_,go',wire.mp hy⟩

theorem readCross (dev : Device P norm_v_kernel.body) (hc : c.val < 2^64)
    {z : State (CTA n)} (snap : Snapshot c x z.mem) (b : ℕ → ℤ)
    (state : At c z 453 (fun t => Pass.list (crossOut c.val b) t.2.val)) :
    Pass.Ready P c z (area c) (Pass.Reduced crossTotalEnd x (crossOut c.val b)) := by
  refine Pass.consume (σ:=Pass.list (crossOut c.val b)) state dev rfl rfl
    (crossTotalTree c.val b) ?_ ?_
  · intro t ht hw s hs
    let i := t.2.val
    have h := t.2.isLt
    let v := Reduction.totals x i
    have go : Through P t (area c) blank z.mem
        (point 453 (unpackRegs (Pass.list (crossOut c.val b) i))) z.mem
        (point crossTotalStart.pc (unpackRegs (liveAt crossTotalStart v (crossOut c.val b) i))) := by
      rw [crossTotalStart,paired,crossOutWire hc h]
      have g := (test_tree (i:=i)).trans (decide_eq_false (by omega : ¬31 < i))
      by_cases lt : i < 8
      · have e := (readBranch h).trans (decide_eq_false (by omega))
        refine through (C:=norm_v_kernel.body)
          (path:=.block 2 [] (.branch false (.block 4 [] (.branch false
            (.block 1 [.vector [lo v,hi v]] .stop))))) (dev.code t) ?_
        exact path%[2,congrArg some g,4,congrArg some e,rfl,readTotal dev ht snap lt,
          rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
      · have e := (readBranch h).trans (decide_eq_true (by omega))
        have zero : v = 0 := by unfold v Reduction.totals; rw [ite_eq_right lt]
        rw [zero]
        refine through (C:=norm_v_kernel.body)
          (path:=.block 2 [] (.branch false (.block 4 [] (.branch true .stop)))) (dev.code t) ?_
        exact path%[2,congrArg some g,4,congrArg some e,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    obtain ⟨_,go',hy⟩ := go.receive (wire.mpr hs) z.mem
    exact ⟨_,go',wire.mp hy⟩
  · intro t _ hw s hs
    let i := t.2.val
    have h := t.2.isLt
    have go : Through P t blank blank z.mem
        (point 453 (unpackRegs (Pass.list (crossOut c.val b) i))) z.mem
        (point crossTotalEnd.pc (unpackRegs (liveAt crossTotalEnd 0 (crossOut c.val b) i))) := by
      rw [crossTotalEnd,paired,crossOutWire hc h]
      have g := (test_tree (i:=i)).trans (decide_eq_true (by omega : 31 < i))
      refine through (C:=norm_v_kernel.body)
        (path:=.block 2 [] (.branch true .stop)) (dev.code t) ?_
      exact path%[2,congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    obtain ⟨_,go',hy⟩ := go.receive (wire.mpr hs) z.mem
    exact ⟨_,go',wire.mp hy⟩

theorem readLast (dev : Device P norm_v_kernel.body) (hc : c.val < 2^64)
    {z : State (CTA n)} (snap : Snapshot c x z.mem)
    (state : At c z 649 (fun t => Pass.list (lastIn c.val) t.2.val)) :
    Pass.Ready P c z (area c) (Pass.Reduced lastTotalEnd x (lastOut c.val)) := by
  refine Pass.consume (σ:=Pass.list (lastIn c.val)) state dev rfl rfl
    (lastTotalTree c.val) ?_ ?_
  · intro t ht hw s hs
    let i := t.2.val
    have h := t.2.isLt
    let v := Reduction.totals x i
    have go : Through P t (area c) blank z.mem
        (point 649 (unpackRegs (Pass.list (lastIn c.val) i))) z.mem
        (point lastTotalStart.pc (unpackRegs (liveAt lastTotalStart v (lastOut c.val) i))) := by
      rw [lastTotalStart,paired,lastInWire hc h,lastOutWire hc]
      have g := (test_tree (i:=i)).trans (decide_eq_false (by omega : ¬31 < i))
      by_cases lt : i < 8
      · have e := (readBranch h).trans (decide_eq_false (by omega))
        refine through (C:=norm_v_kernel.body)
          (path:=.block 2 [] (.branch false (.block 4 [] (.branch false
            (.block 1 [.vector [lo v,hi v]] .stop))))) (dev.code t) ?_
        exact path%[2,congrArg some g,4,congrArg some e,rfl,readTotal dev ht snap lt,
          rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
      · have e := (readBranch h).trans (decide_eq_true (by omega))
        have zero : v = 0 := by unfold v Reduction.totals; rw [ite_eq_right lt]
        rw [zero]
        refine through (C:=norm_v_kernel.body)
          (path:=.block 2 [] (.branch false (.block 4 [] (.branch true .stop)))) (dev.code t) ?_
        exact path%[2,congrArg some g,4,congrArg some e,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    obtain ⟨_,go',hy⟩ := go.receive (wire.mpr hs) z.mem
    exact ⟨_,go',wire.mp hy⟩
  · intro t _ hw s hs
    let i := t.2.val
    have h := t.2.isLt
    have go : Through P t blank blank z.mem
        (point 649 (unpackRegs (Pass.list (lastIn c.val) i))) z.mem
        (point lastTotalEnd.pc (unpackRegs (liveAt lastTotalEnd 0 (lastOut c.val) i))) := by
      rw [lastTotalEnd,paired,lastInWire hc h,lastOutWire hc]
      have g := (test_tree (i:=i)).trans (decide_eq_true (by omega : 31 < i))
      refine through (C:=norm_v_kernel.body)
        (path:=.block 2 [] (.branch true .stop)) (dev.code t) ?_
      exact path%[2,congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    obtain ⟨_,go',hy⟩ := go.receive (wire.mpr hs) z.mem
    exact ⟨_,go',wire.mp hy⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
