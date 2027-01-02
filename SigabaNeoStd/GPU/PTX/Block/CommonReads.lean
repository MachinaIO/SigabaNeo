import SigabaNeoStd.GPU.PTX.Block.Group

/-! # One interval of independent lanes with a common read set -/

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

theorem commonReads {n m : ℕ} {P : Machine (Fin n × Fin m)} {c : Fin n}
    {C : List PInstr} {R W : Loc → Prop} {x : State (Fin n × Fin m)} {M : Mem}
    (code : ∀ t, (P.env t).code = C) (nw : noWarp C = true)
    (cta : ∀ t, P.cta t = t.1.val)
    (writes : Fin m → Loc → Prop)
    (outputs : ∀ l, W l ↔ ∃ a, writes a l)
    (free : ∀ l, W l → ¬R l)
    (unique : ∀ i j l, writes i l → writes j l → i = j)
    (post : Fin m → Thread → Prop)
    (go : ∀ a, ∃ v, Lane P (c,a) R x.mem M (x.thread (c,a)) v (writes a) ∧ post a v)
    (wait : ∀ a v, post a v → Waiting P 0 (c,a) v) :
    ∃ f : Fin n × Fin m → Thread, Spec P (fun t => t.1 = c) 2 R W x ⟨f,M⟩ ∧
      ∀ a, post a (f (c,a)) := by
  choose v run h using go
  let f (t : Fin n × Fin m) := v t.2
  refine ⟨f,Spec.cta ?_ (fun t _ => code t) nw ?_,h⟩
  · refine lanes (fun a => (c,a)) writes ?_ (fun _ _ e => (Prod.mk.inj e).2) outputs
      (fun i l hl => free l ((outputs _).mpr ⟨i,hl⟩)) unique run ?_
    · rintro ⟨k,a⟩; simp
    · rintro ⟨k,a⟩ h'
      change k = c at h'
      subst k
      exact wait _ _ (h a)
  · intro t u ht hu
    rw [cta,cta,ht,hu]

end PtxSym.Block
