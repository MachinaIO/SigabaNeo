import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttSteps

/-! # Waiting and resuming at either CTA barrier -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


def Job.access (d : Job) (b : Plan) (l : Loc) := d.read b l ∨ d.dest b l

theorem Job.allow (l : Loc) (h : d.readOnly b l) : d.access b l := .inl (.inl h)

theorem ready {s : Thread} (h : Live s (Frame.settled b d t j)) :
    Waiting (b.prog heap) 0 t s := by
  rw [Frame.settled] at h
  split at h
  · exact Or.inr ⟨.cta,by decide,by rw [reached,h.pc]; rfl⟩
  split at h
  · exact Or.inr ⟨.cta,by decide,by rw [reached,h.pc]; rfl⟩
  · exact .inl h.pc

theorem group {x y : State b.Lanes}
    (go : Spec (b.prog heap) (blockOf c) 0 (d.access b) (d.dest b) x y) :
    Spec (b.prog heap) (blockOf c) 2 (d.access b) (d.dest b) x y := by
  refine go.cta (C:=transform_kernel.body) (fun _ _ => rfl) rfl ?_
  intro t u ht hu
  exact congrArg Fin.val (hu.trans ht.symm)

theorem geometry (b : Plan) (heap : List Alloc) : Geometry (b.prog heap) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem setupGate {x : State b.Lanes} {f : b.Lanes → Thread}
    (go : Spec (b.prog heap) (blockOf c) 2 (d.access b) (d.dest b) x ⟨f,M⟩)
    (live : ∀ a, Live (f (c,a)) (Frame.settled b d (c,a) j))
    (hj : j < b.n.log2) :
    Spec (b.prog heap) (blockOf c) 2 (d.access b) (d.dest b) x (advance ⟨f,M⟩) ∧
    ∀ a, Live (resume (f (c,a))) (Frame.beginStep b d (c,a) (2^j)) := by
  simp only [Frame.settled,ite_eq_left hj] at live
  refine ⟨go.blockSync (geometry ..) ?_,fun a => ?_⟩
  · rintro ⟨k,a⟩ h
    change k = c at h
    subst k
    exact ⟨(live a).safe,by change reached _ (f (c,a)) .cta; rw [reached,(live a).pc]; rfl⟩
  · exact ⟨(live a).adv.pc,(live a).safe,(live a).reg⟩

theorem lastGate {x : State b.Lanes} {f : b.Lanes → Thread}
    (go : Spec (b.prog heap) (blockOf c) 2 (d.access b) (d.dest b) x ⟨f,M⟩)
    (live : ∀ a, Live (f (c,a)) (Frame.settled b d (c,a) b.n.log2))
    (inv : b.inv = true) :
    Spec (b.prog heap) (blockOf c) 2 (d.access b) (d.dest b) x (advance ⟨f,M⟩) ∧
    ∀ a, Live (resume (f (c,a))) (Frame.beginLast b d (c,a)) := by
  simp only [Frame.settled,lt_self_iff_false,ite_false,ite_eq_left inv] at live
  refine ⟨go.blockSync (geometry ..) ?_,fun a => ?_⟩
  · rintro ⟨k,a⟩ h
    change k = c at h
    subst k
    exact ⟨(live a).safe,by change reached _ (f (c,a)) .cta; rw [reached,(live a).pc]; rfl⟩
  · exact ⟨(live a).adv.pc,(live a).safe,(live a).reg⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
