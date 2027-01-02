import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Leader

/-!
# Completion of a reduction whose result is written by thread zero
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

variable {f : Files n} {U : WriteSet} {F : Mem}

def leader (S : WriteSet) (t : CTA n) := if t.2.val = 0 then S else blank

def finished (P : Machine (CTA n)) (t : CTA n) (s : Thread) :=
  s.pc = (P.env t).code.length ∧ s.fault = false

def Return (P : Machine (CTA n)) (p : Ports) (c : Fin n) (rs : SymRegs)
    (v : ℕ → ℤ) (R U : WriteSet) (N F : Mem) :=
  ∀ t, blockOf c t → ∀ s z, Abs s p.result.pc (regs p p.result t.2.val z rs) →
    (t.2.val = 0 → z = Reduction.block v) →
      ∃ b, Lane P t (leader R t) N F s b (leader U t) ∧ finished P t b

theorem only_leader {t : CTA n} {l : Loc} (h : leader U t l) : t.2.val = 0 ∧ U l := by
  unfold leader at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact h.elim

/-- The last exchange of each warp, followed by independent paths.
Only thread zero may write the result. -/
def ExitPaths (P : Machine (CTA n)) (c : Fin n) (R U : WriteSet) (f : Files n) (N F : Mem) :=
  ∀ w : Fin 8, ∃ u : Files n, Block.Spec P (warpOf c w) 1 (area c) blank ⟨f,N⟩ ⟨u,N⟩ ∧
    ∀ t, warpOf c w t → ∃ b, Lane P t (leader R t) N F (u t) b (leader U t) ∧ finished P t b

theorem ExitPaths.retire (h : ExitPaths P c R U f N F) (dev : Device P C) (w : Fin 8) :
    ∃ y : Files n, Block.Spec P (warpOf c w) 1 (fun l => area c l ∨ assigned (leader R) c w l)
      (assigned (leader U) c w) ⟨f,N⟩ ⟨y,F⟩ ∧ ∀ t, warpOf c w t → finished P t (y t) := by
  classical
  obtain ⟨u,r,act⟩ := h w
  let : Nonempty Thread := ⟨{}⟩
  choose! y steps halt using act
  have tail : Block.Spec P (warpOf c w) 1 (assigned (leader R) c w)
      (assigned (leader U) c w) ⟨u,N⟩ ⟨y,F⟩ := by
    refine warpLanes dev.geom (leader R) (leader U)
      (fun t ht _ a => ⟨t,ht,a⟩) (fun _ => Iff.rfl) ?_ steps
      (fun t ht => .inl (halt t ht).1)
    intro t a ht ha l e b
    have first := (only_leader e).1
    have second := b.elim (fun k => (only_leader k).1) (fun k => (only_leader k).1)
    exact Prod.ext (ht.1.trans ha.1.symm) (Fin.ext (first.trans second.symm))
  refine ⟨y,?_,halt⟩
  simpa only [blank,false_or] using r.seq tail (fun _ _ _ => rfl) (fun _ e => e.elim)

theorem ExitPaths.complete (h : ExitPaths P c R U f N F) (dev : Device P C)
    (diff : ∀ l, U l → ¬area c l) :
    ∃ y : Files n, Block.Spec P (blockOf c) 2 (fun l => area c l ∨ R l) U ⟨f,N⟩ ⟨y,F⟩ ∧
      ∀ t, blockOf c t → finished P t (y t) := by
  choose stop go halt using h.retire dev
  let y (t : CTA n) := stop (warpId t.2) t
  have done (t) (ht : blockOf c t) : finished P t (y t) := halt _ _ ⟨ht,rfl⟩
  refine ⟨y,?_,done⟩
  refine blockWarps dev.geom (fun i l => area c l ∨ assigned (leader R) c i l)
    (assigned (leader U) c) (fun i l a => a.imp id fun ⟨_,_,k⟩ => (only_leader k).2)
    ?_ ?_ ?_ (fun t ht => .inl (done t ht).1)
  · intro l
    refine ⟨fun a => ⟨⟨0,by decide⟩,(c,⟨0,by decide⟩),⟨rfl,by change (0:ℕ)/32 = 0;decide⟩,?_⟩,fun ⟨_,_,_,k⟩ => (only_leader k).2⟩
    simpa [leader] using a
  · rintro i j l ⟨t,ht,a⟩ ((b|⟨u,hu,b⟩)|⟨u,hu,b⟩)
    · exact (diff l (only_leader a).2 b).elim
    all_goals
      have k := (only_leader a).1.trans (only_leader b).1.symm
      exact Fin.ext (ht.2.symm.trans ((congrArg (· / 32) k).trans hu.2))
  · intro i
    refine (go i).change (.refl _) ⟨?_,fun _ _ => rfl⟩
    exact fun t ht => congrArg (fun j => stop j t) (Fin.ext ht.2.symm)

theorem Gather.complete (h : Gather C p rs) (dev : Device P C)
    (snap : Snapshot c v N) (hs : ∀ t, blockOf c t → Abs (f t) (p.bar+1) (pins p t.2.val rs))
    (post : Return P p c rs v R U N F) (diff : ∀ l, U l → ¬area c l) :
    ∃ y : Files n, Block.Spec P (blockOf c) 2 (fun l => area c l ∨ R l) U ⟨f,N⟩ ⟨y,F⟩ ∧
      ∀ t, blockOf c t → finished P t (y t) := by
  refine ExitPaths.complete (C := C) ?_ dev diff
  intro w
  obtain ⟨u,r,hu⟩ := h.reduce dev snap hs w
  refine ⟨u,r,?_⟩
  intro t ht
  obtain ⟨s,z,pre,hz,eq⟩ := hu t ht
  obtain ⟨b,endStep,hb⟩ := post t ht.1 s z hz eq
  have link : Lane P t (leader R t) N F (u t) s blank :=
    (pre.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim) :
      Lane P t blank N F (u t) s blank).inputs (fun _ e => e.elim)
  exact ⟨b,link.before endStep,hb⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
