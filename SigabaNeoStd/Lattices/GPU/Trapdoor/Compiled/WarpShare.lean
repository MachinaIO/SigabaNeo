import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpPass

/-!
# Synchronizing warp stores at a block barrier
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Pass
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp
open Refill (Saved liveAt)

variable {n : ℕ} {P : Machine (CTA n)} {C : List PInstr} {c : Fin n}
    {x : State (CTA n)} {N : Mem} {R : WriteSet} {W : CTA n → WriteSet}
    {a b : Stage} {ρ : Saved} {v : ℕ → ℤ} {pc : ℕ} {σ : ℕ → SymRegs}

variable {q : ℕ} {τ : ℕ → SymRegs} {M : Mem}

def Barrier (C : List PInstr) (q : ℕ) :=
  C[q]? = some (none,.bar (.imm 0) (.imm 0) .sync)

def Tail (P : Machine (CTA n)) (c : Fin n) (N M : Mem) (pc q : ℕ)
    (σ τ : ℕ → SymRegs) (L : CTA n → WriteSet) :=
  ∀ t, blockOf c t → ∀ s, Abs s pc (σ t.2.val) →
    ∃ z, Lane P t blank N M s z (L t) ∧ Abs z q (τ t.2.val)

/-- Each warp runs its remaining local instructions up to a CTA barrier.
The segment may publish a fresh shared pair or leave the old one alone. -/
theorem Pending.sync {L : CTA n → WriteSet} {D : Fin 8 → WriteSet}
    (h : Pending P c x R W N pc σ) (dev : Device P C) (bar : Barrier C q)
    (tail : Tail P c N M pc q σ τ L)
    (stable : ∀ t, blockOf c t → ∀ l, W t l → N l = M l)
    (writes : ∀ i l, D i l ↔ ∃ t, warpOf c i t ∧ L t l)
    (lanes : ∀ i t u, warpOf c i t → warpOf c i u → ∀ l, L t l → blank l ∨ L u l → t = u)
    (warps : ∀ i j l, assigned W c i l ∨ D i l →
      (R l ∨ assigned W c j l) ∨ assigned W c j l ∨ D j l → i = j) :
    ∃ f : Files n, Block.Spec P (blockOf c) 2 R
      (fun l => issued W c l ∨ ∃ i, D i l) x ⟨f,M⟩ ∧
      At c ⟨f,M⟩ (q+1) (fun t => τ t.2.val) := by
  classical
  have run (w : Fin 8) : ∃ f : Files n,
      Block.Spec P (warpOf c w) 1 R
        (fun l => assigned W c w l ∨ D w l) x ⟨f,M⟩ ∧
      ∀ t, warpOf c w t → Abs (f t) q (τ t.2.val) := by
    obtain ⟨g,r,go⟩ := h w
    have write : ∀ t, warpOf c w t →
        ∃ z, Lane P t blank N M (g t) z (L t) ∧ Abs z q (τ t.2.val) := by
      intro t ht
      obtain ⟨s,p,hs⟩ := go t ht
      obtain ⟨z,wr,hz⟩ := tail t ht.1 s hs
      have link : Lane P t blank N M (g t) s blank :=
        p.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim)
      exact ⟨z,link.before wr,hz⟩
    let : Nonempty Thread := ⟨{}⟩
    choose! f store hf using write
    have last : Block.Spec P (warpOf c w) 1 blank (D w) ⟨g,N⟩ ⟨f,M⟩ := by
      refine warpLanes dev.geom (fun _ => blank) L (fun _ _ _ => id)
        (writes w) (lanes w) store ?_
      intro t ht
      refine .inr ⟨.cta,by decide,?_⟩
      change reached (P.env t) (f t) .cta
      rw [reached,dev.code,(hf _ ht).2.1,show C[q]? = _ from bar]
    refine ⟨f,(r.seq last (fun _ e => e.elim) ?_).inputs
      (fun _ e => e.resolve_right id),hf⟩
    rintro l ⟨t,ht,s⟩ _
    exact stable t ht.1 l s
  choose f acts hf using run
  let y : State (CTA n) := ⟨fun t => f (warpId t.2) t,M⟩
  have done : At c y q (fun t => τ t.2.val) :=
    fun t ht => hf (warpId t.2) t ⟨ht,rfl⟩
  have ready := done.cta dev.code bar
  have go : Block.Spec P (blockOf c) 2 R
      (fun l => issued W c l ∨ ∃ i, D i l) x y := by
    refine blockWarps dev.geom (fun _ => R)
      (fun i l => assigned W c i l ∨ D i l)
      (fun _ _ => id) ?_ (fun i j l a b => warps i j l a (b.imp .inl id)) ?_
      (fun _ ht => .inr ⟨.cta,by decide,(ready _ ht).2⟩)
    · intro l
      constructor
      · rintro (⟨t,ht,k⟩ | ⟨i,k⟩)
        · exact ⟨warpId t.2,.inl ⟨t,⟨ht,rfl⟩,k⟩⟩
        · exact ⟨i,.inr k⟩
      · rintro ⟨i,⟨t,ht,k⟩|k⟩
        · exact .inl ⟨t,ht.1,k⟩
        · exact .inr ⟨i,k⟩
    · intro i
      refine (acts i).change (.refl _) ⟨?_,fun _ _ => rfl⟩
      intro t ht
      exact congrArg (fun j => f j t) (Fin.ext ht.2.symm)
  exact ⟨(advance y).thread,go.blockSync dev.geom ready,done.resume⟩

theorem Pending.publish (h : Pending P c x R W N pc σ)
    (dev : Device P C) (free : Private R W) (bar : Barrier C q)
    (store : Tail P c N N pc q σ τ (fun t => share c t.2.val)) :
    ∃ f : Files n, Block.Spec P (blockOf c) 2 R
      (fun l => issued W c l ∨ area c l) x ⟨f,N⟩ ∧
      At c ⟨f,N⟩ (q+1) (fun t => τ t.2.val) :=
  h.sync dev bar store (fun _ _ _ _ => rfl) (share_exact c)
    (fun _ _ _ => share_free) (free.warps c)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Pass
