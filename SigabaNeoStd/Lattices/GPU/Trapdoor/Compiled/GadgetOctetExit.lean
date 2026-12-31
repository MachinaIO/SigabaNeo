import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetOctet

/-!
# The last independent paths of a coefficient

The leader reads back the stored digits and writes the result. All
other lanes retire without touching the row. An atomic maximum may
interleave with the final paths of any other coefficient.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Octet
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine coeff)
open Broadcast (group)

variable {p : Params} {k : ℕ} {g : Goal p k} {M N : Mem}
    {A B : Id p → WriteSet} {x : State (Id p)} {H : Id p → Thread → Prop}

def Exit (g : Goal p k) (M N : Mem) (B : Id p → WriteSet)
    (H : Id p → Thread → Prop) :=
  ∀ t s, coeff t = k → H t s →
    Maximum.Run (machine p) (· = t) 0 (Status.status p) g.cap g.result
      (g.read t) (B t) ⟨fun _ => s,M⟩ N

private theorem finalLane (h : Pending g x M A H) (e : Change g M N B)
    (exit : Exit g M N B H) (t : Id p) (ht : coeff t = k) :
    Maximum.Run (machine p) (· = t) 0 (Status.status p) g.cap g.result
      (g.read t) (fun l => A t l ∨ B t l) x N := by
  obtain ⟨s,path,a⟩ := h.paths t ht
  have pre : Block.Spec (machine p) (· = t) 0 (g.read t) (A t) x ⟨fun _ => s,M⟩ :=
    path.toSpec rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
  have first := Choice.Run.ofSpec (H := fun _ y => y = s) (N := M) pre
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine Maximum.Run.afterChoice first (fun _ _ => Set.finite_singleton s)
    (fun l w => g.sep t ht l (h.owned t ht l w)) ?_ (h.read ht)
    (fun l w => e.write ht l (h.owned t ht l w))
  intro v hv
  exact (exit t s ht a).change
    ⟨fun u hu => (hv u hu).symm,fun _ _ => rfl⟩ (fun _ _ => rfl)

private theorem combine (e : Change g M N A) {y : State (Id p)}
    (paths : ∀ t, coeff t = k → Maximum.Run (machine p) (· = t) 0 (Status.status p)
      g.cap g.result (g.read t) (A t) y N) :
    Maximum.Run (machine p) (group k) 1 (Status.status p) g.cap g.result
      (region k g.read) (region k A) y N := by
  let I := {t : Id p // coeff t = k}
  have parts : Partition (group k) (region k g.read) (region k A)
      (fun (i : I) t => t = i.val) (fun i => g.read i.val) (fun i => A i.val) := by
    refine ⟨fun t => ⟨fun a => ⟨⟨t,a⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.property⟩,
      fun _ _ _ a b => Subtype.ext (a.symm.trans b),
      fun i _ a => ⟨i.val,i.property,a⟩,?_,?_⟩
    · exact fun _ => ⟨fun ⟨t,h,a⟩ => ⟨⟨t,h⟩,a⟩,fun ⟨i,a⟩ => ⟨i.val,i.property,a⟩⟩
    · exact fun i j l a b => Subtype.ext (g.free _ _ i.property j.property l
        (e.owned _ i.property l a) (b.imp_right (e.owned _ j.property l)))
  refine Maximum.Run.promote (r := 0) (Maximum.Run.parallel parts ?_
    (fun i => paths _ i.property)) (Nat.zero_le _)
  rintro l ow (⟨t,ht,r⟩|⟨t,ht,w⟩)
  · exact g.apart t ht l ow r
  exact g.sep t ht l (e.owned t ht l w) ow

theorem Complete.finish (e : Change g M N B) (exit : Exit g M N B H)
    (output : ∀ l, g.output l → region k B l ∧ N l = g.image l) :
    Complete g M H := by
  refine ⟨region k B,N,fun l ⟨t,ht,w⟩ => ⟨t,ht,e.owned t ht l w⟩,output,e.kept,?_⟩
  intro x A pre
  rw [← region_union]
  exact combine (pre.toChange.then e) (finalLane pre e exit)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Octet
