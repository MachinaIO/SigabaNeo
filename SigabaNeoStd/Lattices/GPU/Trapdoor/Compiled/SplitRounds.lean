import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitResult
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitSites

/-!
# Reduction rounds with five CTA barriers
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open NormV (Group)
open PtxSym.Block.Warp

variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {d : Data}
    {c : Group w} {g : Files ((4*w)*1*1)}

/-- The first reduction uses a fresh array. The following two must wait
for all reads before repopulating the same eight shared slots. -/
theorem lowRound (h : Input base w draw work heap d) (c : Group w) :
    let P := machine base w draw work heap
    let N := memory base w draw work heap d 0
    ∃ f : Files ((4*w)*1*1), Block.Spec P (blockOf c) 2 (NormV.reads base w draw work)
      (fun l => issued (NormV.save w draw) c l ∨ area c l) (initial P) ⟨f,N⟩ ∧
      Pass.Ready P c ⟨f,N⟩ (sources c)
        (Pass.Reduced firstResult (d.terms w 0 c) (gathered d w c)) := by
  intro P N
  have dev := layout base w draw work heap
  let a := atBlock d.low w c
  let b := atBlock d.high w c
  let block := c.val%(4*w)
  have snap : Snapshot c.val (d.terms w 0 c) N := installed _ _ _
  have pend := firstPending h c (saved base w draw work heap d 0)
  have bar : Pass.Barrier (kernel base w).body 186 := by unfold Pass.Barrier kernel; cases form base <;> rfl
  obtain ⟨f,go,atBar⟩ := pend.publish (τ := waitFirst a b block) dev
    (NormV.privateData base w draw work) bar (fun t ht _ =>
      initialStore (form base) base w a b block (dev.code t) (dev.window t)
        (dev.localTable ht) snap t.2.isLt)
  have ready := (firstLoadSite (form base) base w a b block).consume dev rfl rfl
    (firstGather (form base) base w a b block) snap atBar
  exact ⟨f,go,ready.inputs (fun _ => .inl)⟩

theorem crossRound (h : Input base w draw work heap d)
    (ready : Pass.Ready (machine base w draw work heap) c
      ⟨g,memory base w draw work heap d 0⟩ (sources c)
      (Pass.Reduced firstResult (d.terms w 0 c) (gathered d w c))) :
    let P := machine base w draw work heap
    let N := memory base w draw work heap d 1
    ∃ f : Files ((4*w)*1*1), Block.Spec P (blockOf c) 2 (sources c)
      (fun l => column base w work 0 c l ∨ area c l)
        ⟨g,memory base w draw work heap d 0⟩ ⟨f,N⟩ ∧
      Pass.Ready P c ⟨f,N⟩ (sources c)
        (Pass.Reduced crossResult (d.terms w 1 c) (carried d base w work c)) := by
  intro P N
  have dev := layout base w draw work heap
  let b := atBlock d.high w c
  let p := resultPtr base w work c
  have snap : Snapshot c.val (d.terms w 1 c) N := installed _ _ _
  have free := independent base w work 0 c
  have pend := ready.reduce (n := (4*w)*1*1) (v := d.terms w 1 c) (N := memory base w draw work heap d 0)
    dev free rfl rfl (crossWarps (form base) base w b p) (fun _ ht _ => toCross h ht)
  have pre : Pass.Barrier (kernel base w).body 380 := by unfold Pass.Barrier kernel; cases form base <;> rfl
  have bar : Pass.Barrier (kernel base w).body 383 := by unfold Pass.Barrier kernel; cases form base <;> rfl
  obtain ⟨f,go,atBar⟩ := pend.republish (n := (4*w)*1*1) (M := N) (τ := Refill.list (later b p))
    dev free pre bar (by rw [leaderOnly base w work 0 c]; exact fun _ e _ => fixed e)
    (fun t ht _ => (crossStore (form base) base w b p).run (dev.code t) (dev.window t)
      (dev.localTable ht) snap t.2.isLt)
  rw [leaderOnly base w work 0 c] at go
  have next := (crossLoadSite (form base) base w b p).consume dev rfl rfl
    (crossGather (form base) base w b p) snap atBar
  exact ⟨f,go,next.inputs (fun _ => .inl)⟩

theorem highRound (h : Input base w draw work heap d)
    (ready : Pass.Ready (machine base w draw work heap) c
      ⟨g,memory base w draw work heap d 1⟩ (sources c)
      (Pass.Reduced crossResult (d.terms w 1 c) (carried d base w work c))) :
    let P := machine base w draw work heap
    let N := memory base w draw work heap d 2
    ∃ f : Files ((4*w)*1*1), Block.Spec P (blockOf c) 2 (sources c)
      (fun l => column base w work 1 c l ∨ area c l)
        ⟨g,memory base w draw work heap d 1⟩ ⟨f,N⟩ ∧
      Pass.Ready P c ⟨f,N⟩ (area c)
        (Pass.Reduced highResult (d.terms w 2 c) (carried d base w work c)) := by
  intro P N
  have dev := layout base w draw work heap
  let b := atBlock d.high w c
  let p := resultPtr base w work c
  have snap : Snapshot c.val (d.terms w 2 c) N := installed _ _ _
  have free := independent base w work 1 c
  have pend := ready.reduce (n := (4*w)*1*1) (v := d.terms w 2 c) (N := memory base w draw work heap d 1)
    dev free rfl rfl (highWarps (form base) base w b p) (fun _ ht _ => toHigh h ht)
  have pre : Pass.Barrier (kernel base w).body 562 := by unfold Pass.Barrier kernel; cases form base <;> rfl
  have bar : Pass.Barrier (kernel base w).body 565 := by unfold Pass.Barrier kernel; cases form base <;> rfl
  obtain ⟨f,go,atBar⟩ := pend.republish (n := (4*w)*1*1) (M := N) (τ := Refill.list (later b p))
    dev free pre bar (by rw [leaderOnly base w work 1 c]; exact fun _ e _ => fixed e)
    (fun t ht _ => (highStore (form base) base w b p).run (dev.code t) (dev.window t)
      (dev.localTable ht) snap t.2.isLt)
  rw [leaderOnly base w work 1 c] at go
  have next := (highLoadSite (form base) base w b p).consume dev rfl rfl
    (highGather (form base) base w b p) snap atBar
  exact ⟨f,go,next⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
