import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttCopyLane
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPassLane
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttScaleLane
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttSync

/-! # Synchronized stages of one polynomial, for all CTA schedules -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


/-- After j stages the contents are fixed. The block is waiting for the
next stage, waiting for the inverse scaling, or already finished. -/
def AtStep (b : Plan) (d : Job) (heap : List Alloc) (c : b.Index) (j : ℕ) :=
  ∃ f : b.Lanes → Thread, Spec (b.prog heap) (blockOf c) 2 (d.access b) (d.dest b)
    (initial (b.prog heap)) ⟨f,d.stageAt b heap j⟩ ∧
    ∀ a, Live (f (c,a)) (Frame.settled b d (c,a) j)

theorem copied (u : Setup b d heap c) : AtStep b d heap c 0 := by
  let P := b.prog heap
  obtain ⟨f,go,hf⟩ := u.free.one.block (P:=P) (x:=initial P) (c:=c) (m:=256)
    (R:=d.access b) (W:=d.dest b) (N:=d.stageAt b heap 0)
    (by decide) Job.allow (fun i hi _ a => .inl (.inr ⟨i,hi,a⟩)) (fun _ => Iff.rfl)
    (fun a s => Live s (Frame.settled b d (c,a) 0)) (by
      intro a
      obtain ⟨x,l,hx⟩ := copyLane (t:=(c,a)) u
      have k := (enterSteps u (t:=(c,a)) (M:=P.init)).chain
        (settle (j:=0) u.valid (Nat.zero_le _))
      obtain ⟨y,r,hy⟩ := k.receive hx (d.stageAt b heap 0)
      exact ⟨y,l.pureEnd r,hy⟩) (fun _ _ h => ready h)
  exact ⟨f,group go,hf⟩

theorem outsideStage (h : b.Valid) (l : Loc) (_ : d.access b l) (w : ¬d.dest b l) :
    (b.prog heap).init l = d.stageAt b heap j l := (Span.outside h.wpos w).symm

theorem passBlock (u : Setup b d heap c) (hj : j < b.n.log2)
    (st : AtStep b d heap c j) : AtStep b d heap c (j+1) := by
  let P := b.prog heap
  obtain ⟨f,go,hf⟩ := st
  obtain ⟨before,live⟩ := setupGate go hf hj
  have pairs := u.valid.split hj
  obtain ⟨g,after,done⟩ := (u.free.two pairs).block
    (P:=P) (x:=advance ⟨f,d.stageAt b heap j⟩) (c:=c) (m:=256)
    (R:=d.access b) (W:=d.dest b) (N:=d.stageAt b heap (j+1))
    (by decide) Job.allow
    (by rintro i hi l ⟨a,x⟩; exact .inr ⟨_,pairs.inside hi a,x⟩)
    (d.pair_cover pairs) (fun a s => Live s (Frame.settled b d (c,a) (j+1)))
    (fun a => passLane u hj (live a)) (fun _ _ h => ready h)
  exact ⟨g,before.overwrite (group after) (outsideStage u.valid (j:=j)),done⟩

theorem stages (u : Setup b d heap c) (hj : j ≤ b.n.log2) : AtStep b d heap c j := by
  induction j with
  | zero => exact copied u
  | succ j ih => exact passBlock u hj (ih (by omega))

theorem block (u : Setup b d heap c) :
    let P := b.prog heap
    ∃ f : b.Lanes → Thread, Spec P (blockOf c) 2 (d.access b) (d.dest b)
      (initial P) ⟨f,d.after b heap⟩ ∧ ∀ a, Live (f (c,a)) (point 508 []) := by
  let P := b.prog heap
  obtain ⟨f,go,hf⟩ := stages u (Nat.le_refl _)
  by_cases inv : b.inv = true
  · obtain ⟨before,live⟩ := lastGate go hf inv
    obtain ⟨g,after,done⟩ := u.free.last.block
      (P:=P) (x:=advance ⟨f,d.stageAt b heap b.n.log2⟩) (c:=c) (m:=256)
      (R:=d.access b) (W:=d.dest b) (N:=d.after b heap)
      (by decide) Job.allow (fun i hi _ a => .inr ⟨i,hi,a⟩) (fun _ => Iff.rfl)
      (fun _ s => Live s (point 508 [])) (fun a => scaleLane u inv (live a))
      (fun _ _ h => .inl h.pc)
    exact ⟨g,before.overwrite (group after) (outsideStage u.valid (j:=b.n.log2)),done⟩
  · have eq : d.after b heap = d.stageAt b heap b.n.log2 := by
      simp only [Job.after,Job.stageAt,Row.result,ite_eq_right inv]
    rw [eq]
    exact ⟨f,go,by simpa only [Frame.settled,lt_self_iff_false,ite_false,ite_eq_right inv] using hf⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
