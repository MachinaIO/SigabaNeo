import SigabaNeoStd.GPU.PTX.Block.MaximumGroup

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! An ordinary group prefix can publish data before a final atomic
phase. The phase may read published bytes and raise the tracked word,
and it must leave those bytes unchanged. -/

set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {t : T} {w : Word} {g : T → Prop} {r cap : ℕ}
  {R W S U : Loc → Prop} {M N : Mem} {x y : State T} {result : T → ℕ}

theorem InRange.grows (h : InRange w cap x) (le : w.Grows cap x.mem y.mem) :
    InRange w cap y := by
  obtain ⟨a,ha,hi⟩ := h
  obtain ⟨b,hb,_,lim⟩ := le _ ha hi
  exact ⟨b,hb,lim⟩

theorem Run.before (pre : Spec P g r R W x y)
    (sep : ∀ l, W l → ¬w.owns l) (sub : ∀ l, S l → W l)
    (tail : Run P g r w cap result S blank y N) :
    Run P g r w cap result R W x y.mem := by
  obtain ⟨k,head⟩ := pre
  obtain ⟨j,post⟩ := tail
  refine ⟨j+k,fun u init bound => ?_⟩
  have h := plain (K := InRange w cap) (cap := cap) (head u init) (fun _ => id) sep bound
    (fun _ _ a b => b.grows a.2)
    (fun _ _ _ a b => b.grows (Word.Grows.same fun l hl => a.1.bytes l (fun e => sep l e hl)))
  refine h.chain ?_ (fun _ => ⟨.refl _,Word.Grows.same (fun _ _ => rfl)⟩)
  rintro z ⟨mid,wz⟩
  have valid := post z (mid.restrict (fun _ => id) sub) wz
  let keep (v : State T) := ∀ l, W l → y.mem l = v.mem l
  refine (valid.protect (E := group P g r w R W cap) (K := keep) mid.bytes rfl
    (fun _ => id) (fun _ _ _ _ e _ => e) ?_ ?_ ?_ ?_).map ?_
  · exact fun _ _ a => ⟨a.1.restrict (fun _ => id)
      (fun l b => .inr (sub l (b.resolve_right (fun e => e.elim)))),a.2⟩
  · exact fun _ _ _ a => ⟨a.1.mono (fun _ => id) (fun _ => id)
      (fun l b => b.imp (fun e => e.elim) id),a.2⟩
  · exact fun _ _ a kv l b => (kv l b).trans (a.1.bytes l (.inr b))
  · exact fun _ _ _ a kv l b => (kv l b).trans
      (a.1.1.bytes l (fun e => sep l b (e.resolve_left (fun u => u.elim))))
  · exact fun v h => ⟨h.1.finished,h.1.lower,fun l a => (h.2 l a).symm⟩

end PtxSym.Block.Maximum
