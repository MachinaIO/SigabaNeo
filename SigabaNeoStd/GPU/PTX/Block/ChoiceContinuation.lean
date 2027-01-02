import SigabaNeoStd.GPU.PTX.Block.ChoiceSequence
import SigabaNeoStd.GPU.PTX.Block.ChoiceBarrier

/-!
# Continuing a lane after a finite local choice

A call can leave different register files while producing the same memory.
A continuation may consume local data stored by its own earlier instructions.
-/

namespace PtxSym.Block.Choice
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {R W U : Loc → Prop}
    {M N F : Mem} {s b : Thread} {H J : Thread → Prop}

/-- A single lane, allowing different final registers and step counts. -/
abbrev Single (P : Machine T) (t : T) (R : Loc → Prop) (M N : Mem) (s : Thread)
    (H : Thread → Prop) (W : Loc → Prop) :=
  Run P (· = t) 0 R W ⟨fun _ => s,M⟩ N (fun _ => H)

theorem Single.plain (p : Lane P t R M N s b W) (h : H b) : Single P t R M N s H W :=
  Run.ofSpec p (fun _ _ => h) (fun _ _ => rfl)

theorem Single.group {G : T → Thread → Prop} {x : State T}
    (p : Single P t R M N s (G t) W) (atLane : x.thread t = s)
    (mem : ∀ l, R l → x.mem l = M l) :
    Run P (· = t) 0 R W x N G := by
  have h := p.change (y := x) (N := N)
    ⟨by rintro _ rfl; exact atLane.symm,fun l e => (mem l e).symm⟩ (fun _ _ => rfl)
  exact h.map (by rintro _ _ rfl u; exact u)

variable [Fintype T]

theorem Single.seq (p : Lane P t R M N s b U) (q : Single P t R N F b H W)
    (start : ∀ l, R l → ¬U l → M l = N l)
    (keep : ∀ l, U l → ¬W l → N l = F l) :
    Single P t R M F s H (fun l => U l ∨ W l) :=
  Run.before p q start keep

theorem Single.before (p : Lane P t R M M s b blank) (q : Single P t R M N b H W) :
    Single P t R M N s H W := by
  simpa only [blank,false_or] using Single.seq p q (fun _ _ _ => rfl) (fun _ e => e.elim)

/-- Resume from every possible return value. In particular a freely clobbered
carry bit need not have a unique final value. -/
theorem Path.resume (p : Path P t R M M H s blank)
    (tail : ∀ b, H b → Single P t R M N b J W) : Single P t R M N s J W := by
  obtain ⟨G,fin,sub,path⟩ := p.finite
  have pre : Single P t R M M s G blank := Path.run path (fun _ e => e.elim)
  have all : Single P t R M N s J (fun l => blank l ∨ W l) := by
    refine pre.then (fun _ _ => fin) ?_ (fun _ _ _ => rfl) (fun _ e => e.elim)
    intro v h
    have q := tail (v t) (sub _ (h t rfl))
    exact q.change ⟨by rintro _ rfl; rfl,fun _ _ => rfl⟩ (fun _ _ => rfl)
  simpa only [blank,false_or] using all

end PtxSym.Block.Choice
