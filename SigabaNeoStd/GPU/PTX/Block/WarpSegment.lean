import SigabaNeoStd.GPU.PTX.Block.WarpRegs
import SigabaNeoStd.GPU.PTX.Block.Warps

namespace PtxSym.Block.Warp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Compose the independent intervals on either side of a register exchange.
Pending steps stay local until every lane reaches its next rendezvous. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {T : Type} {P : Machine T} {g : T → Prop}
  {x y z : State T} {ρ σ : Bank} {pc : ℕ} {o : Offers}

abbrev Full (P : Machine T) (g : T → Prop) := Cover P g .warp

theorem full_warp {n : ℕ} {P : Machine (Threads n)} (d : Geometry P)
    (c : Fin n) (w : Fin 8) : Full P (warpOf c w) := by
  constructor
  · exact ⟨(c,⟨w.val*32,by omega⟩),rfl,by change w.val*32/32 = _;omega⟩
  · exact fun _ h => d.exchangeMember h
  · intro _ _ k _
    refine ⟨(c,⟨32*w.val+k.val,by omega⟩),⟨rfl,?_⟩,?_⟩
    · change (32*w.val+k.val)/32 = w.val
      omega
    · apply Fin.ext
      simp only [Env.lane,d.tid]
      omega

abbrev Segment (P : Machine T) (g : T → Prop) := Spec P g 1 blank blank

theorem Segment.refl (P : Machine T) (g : T → Prop) (x : State T) : Segment P g x x := by
  refine ⟨0,fun v hv w hw => ?_⟩
  exact ⟨fun t ht => (hv.threads _ ht).trans (hw.threads _ ht),fun _ h => h.elim⟩

theorem Segment.chain (a : Segment P g x y) (b : Segment P g y z) : Segment P g x z := by
  simpa only [or_self] using a.seq b (fun _ h => h.elim) (fun _ h => h.elim)

def Pending (P : Machine T) (g : T → Prop) (x : State T) (pc : ℕ) (ρ : Bank) :=
  ∀ t, g t → ∃ s, Lane P t blank x.mem x.mem (x.thread t) s blank ∧ Holds (P.env t) s pc ρ

theorem Pending.sub (h : Pending P g x pc ρ) (ok : live ρ σ) : Pending P g x pc σ := by
  intro t ht
  obtain ⟨s,go,hs⟩ := h t ht
  exact ⟨s,go,hs.sub ok⟩

theorem Pending.localStep (h : Pending P g x pc ρ)
    (step : ∀ t, g t → ∀ s, Holds (P.env t) s pc ρ →
      ∃ z, Lane P t blank x.mem x.mem s z blank ∧ Holds (P.env t) z (pc+1) σ) :
    Pending P g x (pc+1) σ := by
  intro t ht
  obtain ⟨s,go,hs⟩ := h t ht
  obtain ⟨z,step,hz⟩ := step t ht s hs
  exact ⟨z,go.before step,hz⟩

theorem Pending.sync [Fintype T] {span : Span} (h : Pending P g x pc ρ) (grp : Cover P g span)
    (step : ∀ t, g t → ∀ s, Holds (P.env t) s pc ρ →
      ∃ z, Exchange span (P.env t) s o z ∧ Holds (P.env t) z (pc+1) σ) :
    ∃ y, Segment P g x y ∧ Pending P g y (pc+1) σ := by
  classical
  have split : ∀ t, g t → ∃ s z, Lane P t blank x.mem x.mem (x.thread t) s blank ∧
      Exchange span (P.env t) s o z ∧ Holds (P.env t) z (pc+1) σ := by
    intro t ht
    obtain ⟨s,a,hs⟩ := h t ht
    obtain ⟨z,b,hz⟩ := step t ht s hs
    exact ⟨s,z,a,b,hz⟩
  let : Nonempty Thread := ⟨{}⟩
  choose! s z act ex hz using split
  let v : State T := ⟨s,x.mem⟩
  let y : State T := ⟨z,x.mem⟩
  let I := {t : T // g t}
  have pre : Spec P g 0 blank blank x v := by
    refine lanes (fun i : I => i.val) (fun _ => blank)
      (fun t => ⟨fun h => ⟨⟨t,h⟩,rfl⟩,by rintro ⟨i,rfl⟩;exact i.property⟩)
      Subtype.val_injective (fun _ => by simp [blank]) (fun _ _ a => a.elim)
      (fun _ _ _ a => a.elim) (fun i => act _ i.property) ?_
    exact fun t ht => .inr ⟨.exchange span,Nat.zero_lt_one,(ex _ ht).site⟩
  have body : Segment P g x v := by
    apply pre.liftFinal 1
    intro t sc ht _ site u hu
    rw [site.unique (ex _ ht).site]
    exact (grp.members _ ht _).mpr hu
  have post : Segment P g v y := exchange grp ex
  exact ⟨y,body.chain post,fun t ht => ⟨z t,Lane.nil _,hz _ ht⟩⟩

end PtxSym.Block.Warp
