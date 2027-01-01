import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillWarps

/-!
# Coordinating reuse of the shared reduction table between planes
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

variable {σ : Shape} {base width : ℕ} {n : ℕ} {P : Machine (CTA n)} {c : Fin n} {w : Fin 8}
  {f : Files n} {M N : Mem} {R : WriteSet} {a : UInt64} {j x : ℕ} {v : ℕ → ℤ}


/-- The store predicate is reached directly on plane zero. For later
planes the pre-store barrier waits for every read of the old snapshot. -/
def Before (σ : Shape) (P : Machine (CTA n)) (c : Fin n) (R : WriteSet) (f : Files n)
    (M : Mem) (a : UInt64) (j x : ℕ) (v : ℕ → ℤ) :=
  ∀ w : Fin 8, ∃ g : Files n, Block.Spec P (warpOf c w) 1 R blank ⟨f,M⟩ ⟨g,M⟩ ∧
    ∀ t, warpOf c w t → ∃ b, Lane P t blank M M (g t) b blank ∧
      Abs b (σ.pc 157) (waitingWords σ a j x v t.2.val)

theorem Source.reuse (h : Source σ P c R f M a j x v)
    (dev : Device P (σ.kernel base width).body) (hj : j < 11) (ne : j ≠ 0) :
    ∃ g : Files n, Block.Spec P (blockOf c) 2 R blank ⟨f,M⟩ ⟨g,M⟩ ∧
      Before σ P c blank g M a j x v := by
  shapes σ <;>
  · classical
    have run (w : Fin 8) : ∃ g : Files n, Block.Spec P (warpOf c w) 1 R blank ⟨f,M⟩ ⟨g,M⟩ ∧
        ∀ t, warpOf c w t → Abs (g t) (σ.pc 156) (waitingWords σ a j x v t.2.val) := by
      obtain ⟨u,pre,go⟩ := h.reduce dev hj w
      rw [beforeStore,ite_eq_right ne] at go
      let : Nonempty Thread := ⟨{}⟩
      choose! g acts done using go
      have last : Block.Spec P (warpOf c w) 1 blank blank ⟨u,M⟩ ⟨g,M⟩ := by
        refine warpLanes dev.geom (fun _ => blank) (fun _ => blank) (fun _ _ _ => id)
          (by simp [blank]) (fun _ _ _ _ _ e => e.elim) acts ?_
        intro t ht
        refine .inr ⟨.cta,by decide,?_⟩
        change reached (P.env t) (g t) .cta
        rw [reached,dev.code,(done _ ht).2.1]
        rfl
      exact ⟨g,pre.overwrite (last.inputs (fun _ e => e.elim)) (fun _ _ _ => rfl),done⟩
    choose g exec ok using run
    let y : State (CTA n) := ⟨fun t => g (warpId t.2) t,M⟩
    have done : At c y (σ.pc 156) (fun t => waitingWords σ a j x v t.2.val) :=
      fun t ht => ok _ t ⟨ht,rfl⟩
    have ready := done.cta dev.code rfl
    have all : Block.Spec P (blockOf c) 2 R blank ⟨f,M⟩ y := by
      refine blockWarps dev.geom (fun _ => R) (fun _ => blank) (fun _ _ => id)
        (by simp [blank]) (fun _ _ _ e => e.elim) ?_
            (fun _ ht => .inr ⟨.cta,by decide,(ready _ ht).2⟩)
      intro w
      refine (exec w).change (.refl _) ⟨?_,fun _ e => e.elim⟩
      intro t ht
      exact congrArg (fun i => g i t) (Fin.ext ht.2.symm)
    refine ⟨(advance y).thread,all.blockSync dev.geom ready,?_⟩
    intro w
    exact ⟨_,Segment.refl P (warpOf c w) (advance y),
      fun t ht => ⟨_,Lane.nil _,done.resume t ht.1⟩⟩

theorem Before.publish (h : Before σ P c R f M a j x v)
    (dev : Device P (σ.kernel base width).body) (free : ∀ l, area c l → ¬ R l)
    (snap : Snapshot c v N) :
    ∃ g : Files n, Block.Spec P (blockOf c) 2 R (area c) ⟨f,M⟩ ⟨g,N⟩ ∧
      ∀ t, blockOf c t → Abs (g t) (σ.pc 162) (waiting σ a j x t.2.val) := by
  shapes σ <;>
  · classical
    have run (w : Fin 8) : ∃ g : Files n, Block.Spec P (warpOf c w) 1 R (slot c w) ⟨f,M⟩ ⟨g,N⟩ ∧
        ∀ t, warpOf c w t → Abs (g t) (σ.pc 161) (waiting σ a j x t.2.val) := by
      obtain ⟨u,pre,go⟩ := h w
      have store : ∀ t, warpOf c w t → ∃ b, Lane P t blank M N (u t) b (share c t.2.val) ∧
          Abs b (σ.pc 161) (waiting σ a j x t.2.val) := by
        intro t ht
        obtain ⟨s,r,hs⟩ := go t ht
        obtain ⟨b,wr,hb⟩ := write (M := M) (dev.code t) (dev.window t) (dev.localTable ht.1)
          snap t.2.isLt hs
        have link : Lane P t blank M N (u t) s blank :=
          r.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim)
        exact ⟨b,link.before wr,hb⟩
      let : Nonempty Thread := ⟨{}⟩
      choose! g acts done using store
      have last : Block.Spec P (warpOf c w) 1 blank (slot c w) ⟨u,M⟩ ⟨g,N⟩ := by
        refine warpLanes dev.geom (fun _ => blank) (fun t => share c t.2.val) (fun _ _ _ => id)
          (share_exact _ _) (fun _ _ => share_free) acts ?_
        intro t ht
        refine .inr ⟨.cta,by decide,?_⟩
        change reached (P.env t) (g t) .cta
        rw [reached,dev.code,(done _ ht).2.1]
        rfl
      refine ⟨g,?_,done⟩
      simpa only [blank,or_false,false_or] using pre.seq last (fun _ e => e.elim)
          (fun _ e => e.elim)
    choose g exec ok using run
    let y : State (CTA n) := ⟨fun t => g (warpId t.2) t,N⟩
    have done : At c y (σ.pc 161) (fun t => waiting σ a j x t.2.val) :=
      fun t ht => ok _ t ⟨ht,rfl⟩
    have ready := done.cta dev.code rfl
    have all : Block.Spec P (blockOf c) 2 R (area c) ⟨f,M⟩ y := by
      refine blockWarps dev.geom (fun _ => R) (fun i => slot c i) (fun _ _ => id)
        (fun _ => Iff.rfl) ?_ ?_ (fun _ ht => .inr ⟨.cta,by decide,(ready _ ht).2⟩)
      · intro i k l old new
        exact Fin.ext (distinct old (new.resolve_left (free l ⟨i,old⟩))).2
      · intro w
        refine (exec w).change (.refl _) ⟨?_,fun _ _ => rfl⟩
        intro t ht
        exact congrArg (fun i => g i t) (Fin.ext ht.2.symm)
    exact ⟨(advance y).thread,all.blockSync dev.geom ready,done.resume⟩

theorem Source.publish (h : Source σ P c R f M a j x v)
    (dev : Device P (σ.kernel base width).body) (hj : j < 11)
    (free : j = 0 → ∀ l, area c l → ¬ R l) (snap : Snapshot c v N) :
    ∃ g : Files n, Block.Spec P (blockOf c) 2 R (area c) ⟨f,M⟩ ⟨g,N⟩ ∧
      ∀ t, blockOf c t → Abs (g t) (σ.pc 162) (waiting σ a j x t.2.val) := by
  by_cases hz : j = 0
  · subst j
    exact Before.publish (h.reduce dev hj) dev (free rfl) snap
  obtain ⟨u,r,next⟩ := h.reuse dev hj hz
  obtain ⟨g,s,done⟩ := next.publish dev (fun _ _ e => e.elim) snap
  refine ⟨g,?_,done⟩
  simpa only [blank,or_false,false_or] using r.seq s (fun _ e => e.elim) (fun _ e => e.elim)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
