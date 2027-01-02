import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpRead

/-! # Completing a warp reduction with independent per-lane outputs -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Pass

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {n : ℕ} {P : Machine (CTA n)} {C : List PInstr} {c : Fin n}
  {x : State (CTA n)} {N : Mem} {R : WriteSet} {W : CTA n → WriteSet}

theorem Ready.finish {post : CTA n → Thread → Prop}
    (h : Ready P c x R post) (dev : Device P C) (free : Independent R W)
    (last : ∀ t, blockOf c t → ∀ s, post t s →
      ∃ z, Lane P t R x.mem N s z (W t) ∧ finished P t z) :
    ∃ f : Files n, Block.Spec P (blockOf c) 2 R (issued W c) x ⟨f,N⟩ ∧
      ∀ t, blockOf c t → finished P t (f t) := by
  classical
  have one (w : Fin 8) : ∃ y : Files n, Block.Spec P (warpOf c w) 1 R
      (assigned W c w) x ⟨y,N⟩ ∧ ∀ t, warpOf c w t → finished P t (y t) := by
    obtain ⟨g,pre,step⟩ := h w
    have go (t) (ht : warpOf c w t) :
        ∃ z, Lane P t R x.mem N (g t) z (W t) ∧ finished P t z := by
      obtain ⟨s,r,hs⟩ := step t ht
      obtain ⟨z,q,hz⟩ := last t ht.1 s hs
      have link : Lane P t R x.mem N (g t) s blank :=
        Block.Spec.inputs (r.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim))
          (fun _ e => e.elim)
      exact ⟨z,link.before q,hz⟩
    let : Nonempty Thread := ⟨{}⟩
    choose! y path halt using go
    have tail : Block.Spec P (warpOf c w) 1 R (assigned W c w) ⟨g,x.mem⟩ ⟨y,N⟩ :=
      warpLanes dev.geom (fun _ => R) W (fun _ _ _ => id) (fun _ => Iff.rfl)
        (fun t u _ _ l a b => free.unique _ _ _ a (b.resolve_left (free.free t l a))) path
        (fun t ht => .inl (halt t ht).1)
    refine ⟨y,?_,halt⟩
    have both := (pre.seq tail (fun _ _ _ => rfl) (fun _ e => e.elim)).inputs
      (S:=R) (fun _ e => e.elim id id)
    simpa only [blank,false_or] using both
  choose stop go halt using one
  let y (t : CTA n) := stop (warpId t.2) t
  have done (t) (ht : blockOf c t) : finished P t (y t) := halt _ _ ⟨ht,rfl⟩
  refine ⟨y,?_,done⟩
  refine blockWarps dev.geom (fun _ => R) (assigned W c) (fun _ _ => id)
    ?_ ?_ ?_ (fun t ht => .inl (done t ht).1)
  · intro l
    exact ⟨fun ⟨t,ht,e⟩ => ⟨warpId t.2,t,⟨ht,rfl⟩,e⟩,fun ⟨_,t,ht,e⟩ => ⟨t,ht.1,e⟩⟩
  · rintro i j l ⟨t,ht,a⟩ b
    obtain ⟨u,hu,hb⟩ := b.resolve_left (free.free t _ a)
    obtain rfl := free.unique t u _ a hb
    exact Fin.ext (ht.2.symm.trans hu.2)
  · intro i
    refine (go i).change (.refl _) ⟨?_,fun _ _ => rfl⟩
    exact fun t ht => congrArg (fun j => stop j t) (Fin.ext ht.2.symm)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Pass
