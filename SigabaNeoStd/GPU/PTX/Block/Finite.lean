import SigabaNeoStd.GPU.PTX.Block.ChoiceFinite
import SigabaNeoStd.GPU.PTX.Block.Segment

/-! # Composition of lane programs with finite register choices

Preserve the bytes produced by the first program that the second program
leaves untouched. Each continuation may have a different step bound. -/

namespace PtxSym.Block.Choice
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {R W U S : Loc → Prop}
  {M N V : Mem} {s z : Thread} {H J : Thread → Prop}

theorem FiniteLane.read (h : FiniteLane P t R M N s H W) (sub : ∀ l, R l → S l) :
    FiniteLane P t S M N s H W := by
  obtain ⟨_,fin,fit,run⟩ := h
  exact ⟨_,fin,fit,run.inputs sub⟩

theorem FiniteLane.change (h : FiniteLane P t R M N s H W)
    (out : ∀ l, W l → N l = V l) : FiniteLane P t R M V s H W := by
  obtain ⟨_,fin,fit,run⟩ := h
  exact ⟨_,fin,fit,run.change (Agreement.refl _) out⟩

theorem FiniteLane.cast (h : FiniteLane P t R M N s H W) (eq : ∀ l, W l ↔ U l) :
    FiniteLane P t R M N s H U :=
  (funext fun l => propext (eq l)) ▸ h

variable [Fintype T]

theorem FiniteLane.bind (h : FiniteLane P t R M N s H W)
    (tail : ∀ z, H z → FiniteLane P t R N V z J U)
    (start : ∀ l, R l → ¬W l → M l = N l)
    (keep : ∀ l, W l → ¬U l → N l = V l) :
    FiniteLane P t R M V s J (fun l => W l ∨ U l) := by
  classical
  obtain ⟨F,fin,sub,head⟩ := h
  have small : Finite {z // F z} := fin.to_subtype
  choose G finite incl run using fun z : {z // F z} => tail z.val (sub _ z.property)
  let K (z : Thread) := ∃ i, G i z
  refine ⟨K,?_,?_,head.then (fun _ _ => fin) ?_ start keep⟩
  · have eq : {z | K z} = ⋃ i, {z | G i z} := by ext z; simp [K]
    rw [eq]
    exact Set.finite_iUnion finite
  · rintro z ⟨i,hi⟩
    exact incl i z hi
  · intro v hv
    have p := (run ⟨v t,hv t rfl⟩).group (G:=fun _ => G ⟨v t,hv t rfl⟩)
      (x:=⟨v,N⟩) rfl (fun _ _ => rfl)
    exact p.map fun _ _ _ h => ⟨_,h⟩

theorem FiniteLane.continueAt (h : FiniteLane P t R M M s H blank)
    (tail : ∀ z, H z → FiniteLane P t R M V z J U) :
    FiniteLane P t R M V s J U :=
  (h.bind tail (fun _ _ _ => rfl) (fun _ e => e.elim)).cast (fun _ => ⟨fun a => a.elim False.elim id,Or.inr⟩)

theorem FiniteLane.keep (h : FiniteLane P t R M N s H W)
    (sub : ∀ l, W l → U l) (read : ∀ l, U l → R l)
    (eq : ∀ l, U l → ¬W l → M l = N l) :
    FiniteLane P t R M N s H U := by
  have nil : Lane P t R M M s s U :=
    Spec.keep (Lane.nil s) (fun _ e => e.elim) read (fun _ _ _ => rfl)
  exact (FiniteLane.seq nil h (fun _ _ _ => rfl) eq).cast
    (fun l => ⟨fun v => v.elim id (sub l),Or.inl⟩)

end PtxSym.Block.Choice
