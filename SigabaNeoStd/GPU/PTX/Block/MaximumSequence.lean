import SigabaNeoStd.GPU.PTX.Block.ChoiceSequence
import SigabaNeoStd.GPU.PTX.Block.MaximumPrefix

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! A prefix whose local states depend on the schedule may precede a
final atomic phase. The prefix leaves finitely many thread states, each
continuation has its own step bound, and their maximum bounds the group.
The prefix must not write the tracked word. -/

set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {w : Word} {g : T → Prop} {r cap : ℕ}
  {R W U : Loc → Prop} {M N : Mem} {x : State T} {result : T → ℕ}
  {H : T → Thread → Prop}

/-- Continue a bounded group with a final atomic phase started from its
specified bytes. The phase may read and overwrite the earlier outputs,
and other groups may raise the tracked word throughout. -/
theorem Run.afterChoice [Fintype T] (pre : Choice.Run P g r R W x M H)
    (finite : ∀ t, g t → Set.Finite {s | H t s})
    (sep : ∀ l, W l → ¬w.owns l)
    (tail : ∀ v : T → Thread, (∀ t, g t → H t (v t)) →
      Run P g r w cap result R U ⟨v,M⟩ N)
    (start : ∀ l, R l → ¬W l → x.mem l = M l)
    (keep : ∀ l, W l → ¬U l → M l = N l) :
    Run P g r w cap result R (fun l => W l ∨ U l) x N := by
  obtain ⟨k,head⟩ := pre
  obtain ⟨m,hm⟩ := Choice.uniform (R := R) (M := M) x.thread finite
    (fun j u => InRange w.target cap u → (group P g r w.target R U cap).Bounded
      (Outcome P g w.target cap result U N) j u) tail
  let E := group P g r w.target R (fun l => W l ∨ U l) cap
  refine ⟨m+k,fun u eq bound => ?_⟩
  let input (v : State T) := InRange w.target cap v ∧ ∀ l, R l → ¬W l → v.mem l = M l
  have first := (head u eq).protect (E := E) (K := input)
    ⟨bound,fun l hl hw => (eq.bytes l hl).symm.trans (start l hl hw)⟩ rfl (fun _ => id)
    (fun _ _ _ _ a _ => a)
    (fun _ _ a => a.1.restrict (fun _ => id) (fun _ hl => hl.imp id .inl))
    (fun _ _ _ a => ⟨a.mono (fun _ => id) (fun _ _ => trivial) (fun _ hl => .inl (.inl hl)),
      Target.Grows.same fun l hl => a.1.bytes l (fun hw => sep l hw hl)⟩)
    (fun _ _ a kept => ⟨kept.1.grows a.2,
      fun l hl hw => (a.1.bytes l (.inl hl)).symm.trans (kept.2 l hl hw)⟩)
    (fun _ _ _ a kept =>
      ⟨kept.1.grows (Target.Grows.same fun l hl => a.1.bytes l (fun hw => sep l hw hl)),
        fun l hl hw => (a.1.bytes l hw).symm.trans (kept.2 l hl hw)⟩)
  refine first.chain ?_ (fun _ => ⟨Agreement.refl _,Target.Grows.same (fun _ _ => rfl)⟩)
  rintro y ⟨⟨threads,bytes⟩,range,kept⟩
  obtain ⟨j,hj,proof⟩ := hm y threads (by
    intro l hl
    by_cases hw : W l
    · exact (bytes l hw).symm
    · exact (kept l hl hw).symm)
  have second := (proof range).grow hj
  let old (v : State T) := ∀ l, W l → ¬U l → v.mem l = N l
  refine (second.protect (E := E) (K := old) (fun l hl hu => (bytes l hl).trans (keep l hl hu))
    rfl (fun _ => id)
    (fun _ _ _ _ a _ => a)
    (fun _ _ a => ⟨a.1.restrict (fun _ => id) (fun _ hl => hl.imp id .inr),a.2⟩)
    (fun _ _ _ a => ⟨a.1.mono (fun _ => id) (fun _ => id) (fun _ hl => hl.imp .inr id),a.2⟩)
    (fun _ _ a kept l hl hu => (a.1.bytes l (.inr (.inl hl))).symm.trans (kept l hl hu))
    (fun _ _ _ a kept l hl hu =>
      (a.1.1.bytes l (fun e => e.elim hu (sep l hl))).symm.trans (kept l hl hu))).map ?_
  rintro z ⟨done,rest⟩
  refine ⟨done.finished,done.lower,fun l hl => ?_⟩
  by_cases hu : U l
  · exact done.stores l hu
  · exact rest l (hl.resolve_right hu) hu

end PtxSym.Block.Maximum
