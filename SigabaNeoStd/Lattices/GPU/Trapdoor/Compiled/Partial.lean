import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpTotals

/-!
# Joining eight partial sums at the shared-memory barrier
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

theorem Private.warps (h : Private R W) (c : Fin n) (i j : Fin 8) (l : Loc)
    (a : assigned W c i l ∨ slot c i l)
    (b : (R l ∨ assigned W c j l) ∨ assigned W c j l ∨ slot c j l) : i = j := by
  rcases a with ⟨t,ht,tv⟩ | a
  · have same : assigned W c j l → i = j := by
      rintro ⟨u,hu,uv⟩
      obtain rfl := h.unique _ _ _ tv uv
      exact Fin.ext (ht.2.symm.trans hu.2)
    rcases b with (b|b)|b|b
    · exact (h.free t l tv b).elim
    · exact same b
    · exact same b
    · exact (h.outputs _ _ _ ⟨j,b⟩ tv).elim
  · have sep : ¬assigned W c j l := fun ⟨u,_,uv⟩ => h.outputs _ _ _ ⟨i,a⟩ uv
    rcases b with (b|b)|b|b
    · exact (h.inputs _ _ ⟨i,a⟩ b).elim
    · exact (sep b).elim
    · exact (sep b).elim
    · exact Fin.ext (distinct a b).2

theorem Scatter.publish (h : Scatter C p rs) (dev : Device P C)
    (free : Private R W) (init : Begin P p c rs v R W N) (snap : Snapshot c v N) :
    ∃ f : Files n, Block.Spec P (blockOf c) 2 (fun l => R l ∨ issued W c l)
      (fun l => issued W c l ∨ area c l) (initial P) ⟨f,N⟩ ∧
      ∀ t, blockOf c t → Abs (f t) (p.bar+1) (pins p t.2.val rs) := by
  choose f acts hf using h.warp dev free init snap
  let y : State (CTA n) := ⟨fun t => f (warpId t.2) t,N⟩
  have done : At c y p.bar (fun t => pins p t.2.val rs) :=
    fun t ht => hf (warpId t.2) t ⟨ht,rfl⟩
  have ready := done.cta dev.code h.sync
  have go : Block.Spec P (blockOf c) 2 (fun l => R l ∨ issued W c l)
      (fun l => issued W c l ∨ area c l) (initial P) y := by
    refine blockWarps dev.geom (fun i l => R l ∨ assigned W c i l)
      (fun i l => assigned W c i l ∨ slot c i l)
      (fun _ _ b => b.imp id fun ⟨t,ht,k⟩ => ⟨t,ht.1,k⟩) ?_ (free.warps c) ?_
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

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
