import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Partial

/-!
# The first warp reduces all eight sums after the barrier
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

variable {n : ℕ} {P : Machine (CTA n)} {C : List PInstr} {p : Ports}
    {c : Fin n} {w : Fin 8} {rs : SymRegs} {v : ℕ → ℤ}
    {R : WriteSet} {W : CTA n → WriteSet} {N : Mem}

variable {f : Files n}

def Remaining (P : Machine (CTA n)) (p : Ports) (c : Fin n) (w : Fin 8)
    (rs : SymRegs) (v : ℕ → ℤ) (f : Files n) (N : Mem) :=
  ∀ t, warpOf c w t → ∃ s z, Lane P t blank N N (f t) s blank ∧
    Abs s p.result.pc (regs p p.result t.2.val z rs) ∧ (t.2.val = 0 → z = Reduction.block v)

theorem Gather.lead (h : Gather C p rs) (dev : Device P C)
    (snap : Snapshot c v N)
    (hs : ∀ t, blockOf c t → Abs (f t) (p.bar+1) (pins p t.2.val rs)) :
    ∃ y : Files n, Block.Spec P (warpOf c 0) 1 (area c) blank ⟨f,N⟩ ⟨y,N⟩ ∧
      Remaining P p c 0 rs v y N := by
  have front := h.tree.interval dev.geom dev.code c (Reduction.totals v)
  have load : ∀ t, warpOf c 0 t → ∃ a, Lane P t (area c) N N (f t) a blank ∧ Holds (P.env t) a
      p.reload.pc (p.reload.input (Reduction.totals v) (bank p 0 rs)) := by
    intro t ht
    have hi : t.2.val < 32 := by
      have he : t.2.val / 32 = 0 := ht.2
      omega
    obtain ⟨a,r,ha⟩ := h.read (N := N) (dev.code t) (dev.window t)
      (dev.localTable ht.1) snap hi (hs _ ht.1)
    refine ⟨a,r,of_words ?_ (fits p h.source 0 _ rs _)⟩
    have eq : (P.env t).lane.val = t.2.val := by
      simp only [Env.lane,dev.geom.tid,Nat.mod_eq_of_lt hi]
    rwa [reg_words _ h.source,numbering dev.geom ht,eq]
  obtain ⟨y,r,hy⟩ := front.enter (x := ⟨f,N⟩) (R := area c) (W := blank)
    dev.geom (fun _ => area c) (fun _ => blank)
    (fun _ _ _ => id) (fun _ => by simp [blank]) (fun _ _ _ _ _ e => e.elim) load
  refine ⟨y.thread,r,?_⟩
  intro t ht
  obtain ⟨s,pre,hb⟩ := hy _ ht
  have hv := hb.words (fits p h.sink 0 _ rs _)
  rw [reg_words _ h.sink,numbering dev.geom ht] at hv
  refine ⟨s,_,pre.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim),hv,?_⟩
  intro hz
  have lane : (P.env t).lane.val = 0 := by simp [Env.lane,dev.geom.tid,hz]
  rw [lane,Reduction.block]

theorem Gather.reduce (h : Gather C p rs) (dev : Device P C)
    (snap : Snapshot c v N)
    (hs : ∀ t, blockOf c t → Abs (f t) (p.bar+1) (pins p t.2.val rs)) (w : Fin 8) :
    ∃ y : Files n, Block.Spec P (warpOf c w) 1 (area c) blank ⟨f,N⟩ ⟨y,N⟩ ∧
      Remaining P p c w rs v y N := by
  by_cases he : w = 0
  · subst w
    exact h.lead dev snap hs
  refine ⟨f,(Segment.refl P (warpOf c w) ⟨f,N⟩).inputs (fun _ a => a.elim),?_⟩
  intro t ht
  have hw := ht.2
  have hi : 31 < t.2.val := by omega
  obtain ⟨z,b,hz⟩ := h.other (R := blank) (M := N) (N := N) (dev.code t)
    (dev.window t) t.2.isLt hi (hs _ ht.1)
  exact ⟨z,0,b,hz,fun _ => by omega⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
