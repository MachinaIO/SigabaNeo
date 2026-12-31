import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpShare

/-!
# Proving safe reuse of the per-warp slots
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

/-- The barrier before a reused table separates all reads of the previous
round from the next round of writes, including those by inactive warps. -/
theorem Pending.reuse (h : Pending P c x R W N pc σ)
    (dev : Device P C) (free : Independent R W) (bar : Barrier C pc) :
    ∃ f : Files n, Block.Spec P (blockOf c) 2 R
      (issued W c) x ⟨f,N⟩ ∧ At c ⟨f,N⟩ (pc+1) (fun t => σ t.2.val) := by
  have noop : Tail P c N N pc pc σ σ (fun _ => blank) :=
    fun _ _ _ e => ⟨_,Lane.nil _,e⟩
  have bound (i j : Fin 8) (l : Loc) (a : assigned W c i l ∨ blank l)
      (b : (R l ∨ assigned W c j l) ∨ assigned W c j l ∨ blank l) : i = j := by
    obtain ⟨t,ht,hv⟩ := a.resolve_right id
    obtain ⟨u,hu,hw⟩ :=
      b.elim (fun d => d.resolve_left (free.free t l hv)) (fun d => d.resolve_right id)
    obtain rfl := free.unique _ _ _ hv hw
    exact Fin.ext (ht.2.symm.trans hu.2)
  simpa only [blank,exists_false,or_false] using h.sync (D := fun _ => blank)
    dev bar noop (fun _ _ _ _ => rfl) (by simp [blank]) (fun _ _ _ _ _ _ e => e.elim) bound

theorem publishAfter (h : At c x pc (fun t => σ t.2.val))
    (dev : Device P C) (bar : Barrier C q)
    (store : Tail P c x.mem M pc q σ τ (fun t => share c t.2.val)) :
    ∃ f : Files n, Block.Spec P (blockOf c) 2 blank (area c) x ⟨f,M⟩ ∧
      At c ⟨f,M⟩ (q+1) (fun t => τ t.2.val) := by
  have p : Pending P c x blank (fun _ => blank) x.mem pc σ := by
    intro w
    have no : assigned (fun _ => blank) c w = blank := by
      funext l
      simp [assigned,blank]
    rw [no]
    exact ready (P := P) (R := blank) h w
  have priv : Private blank (fun _ : CTA n => blank) :=
    ⟨fun _ _ z => z.elim,fun _ _ _ z => z.elim,fun _ _ _ => id,fun _ _ _ _ => id⟩
  simpa only [issued,blank,and_false,exists_false,false_or] using!
    p.sync dev bar store (fun _ _ _ z => z.elim) (share_exact c)
      (fun _ _ _ => share_free) (priv.warps c)

theorem Pending.republish (h : Pending P c x R W N pc σ)
    (dev : Device P C) (free : Independent R W) (pre : Barrier C pc)
    (bar : Barrier C q) (stable : ∀ l, issued W c l → ¬ area c l → N l = M l)
    (store : Tail P c N M (pc+1) q σ τ (fun t => share c t.2.val)) :
    ∃ f : Files n, Block.Spec P (blockOf c) 2 R
      (fun l => issued W c l ∨ area c l) x ⟨f,M⟩ ∧
      At c ⟨f,M⟩ (q+1) (fun t => τ t.2.val) := by
  obtain ⟨g,r,hg⟩ := h.reuse dev free pre
  obtain ⟨f,s,hf⟩ := publishAfter hg dev bar store
  exact ⟨f,(r.seq s (fun _ e => e.elim) stable).inputs (fun _ e => e.resolve_right id),hf⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Pass
