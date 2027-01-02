import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttCopyWrite

/-! # All iterations assigned to one lane before the first barrier -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


theorem copyIteration (u : Setup b d heap t.1) (hi : i < b.n)
    (s : Thread) (live : Live s (Frame.copy b d t i)) :
    let P := b.prog heap
    ∃ z, Lane P t (sourceRead b d i) P.init (d.stageAt b heap 0) s z (d.output.cell b.w i) ∧
      Live z (Frame.copy b d t (i+256)) := by
  have g := strideGuard u.valid hi (Nat.le_refl b.n)
  have next := nextIndex u.valid hi
  rw [Frame.copy,ite_eq_left hi] at live
  by_cases inv : b.inv = true
  · rw [ite_eq_left inv] at live
    refine (readInv u hi).send ((writeInv u hi inv).thenPure ?_) live
    rw [Frame.copy]
    split
    · rename_i lt
      refine through (C:=transform_kernel.body)
        (path:=.block 3 [] (.branch true .stop)) rfl ?_
      exact path%[3,congrArg some (g.trans (decide_eq_true lt)),rfl,rfl,congrArg some next,kept% 17]
    · rename_i ge
      refine through (C:=transform_kernel.body)
        (path:=.block 3 [] (.branch false (.branch true .stop))) rfl ?_
      exact path%[3,congrArg some (g.trans (decide_eq_false ge)),rfl,rfl,rfl,kept% 14]
  · rw [ite_eq_right inv] at live
    refine (readFwd u hi).send ((writeFwd u hi (by simpa using inv)).thenPure ?_) live
    rw [Frame.copy]
    split
    · rename_i lt
      refine through (C:=transform_kernel.body)
        (path:=.block 3 [] (.branch true .stop)) rfl ?_
      exact path%[3,congrArg some (g.trans (decide_eq_true lt)),rfl,rfl,congrArg some next,kept% 18]
    · rename_i ge
      refine through (C:=transform_kernel.body)
        (path:=.block 3 [] (.branch false .stop)) rfl ?_
      exact path%[3,congrArg some (g.trans (decide_eq_false ge)),rfl,rfl,kept% 14]

theorem copyLane (u : Setup b d heap t.1) :
    let P := b.prog heap
    ∃ z, Lane P t (Stride.reads (d.readOnly b) (d.input.cell b.w) b.n 256 t.2)
      P.init (d.stageAt b heap 0) (P.env t).start z
      (Stride.stripe (d.output.cell b.w) b.n 256 t.2) ∧ Live z (Frame.opened b d t) := by
  let P := b.prog heap
  obtain ⟨x,h,hx⟩ := (start u (t:=t)).receive (Live.refl rfl) (d.stageAt b heap 0)
  obtain ⟨y,k,hy⟩ := u.free.one.loop (P:=P) (t:=t) (M:=P.init) (N:=d.stageAt b heap 0)
    (m:=256) (by decide) (fun i x => Live x (Frame.copy b d t i))
    (fun x => Live x (Frame.opened b d t))
    (fun i hi => copyIteration u hi) (by
      intro i hi x live
      rwa [Frame.copy,ite_eq_right (not_lt.mpr hi)] at live) hx
  exact ⟨y,(h.read (fun _ h => Or.inl h)).before k,hy⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
