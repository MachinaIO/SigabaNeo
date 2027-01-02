import SigabaNeoStd.GPU.PTX.Block.MaximumGroup

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! A lane may end with an ordinary segment after its last atomic maximum.
The registers returned by the atoms depend on the schedule, so the segment
starts from one of finitely many thread states. It may overwrite bytes that
the earlier code reads, and it must leave the tracked word alone. -/

set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {t : T} {w : Word} {cap : ℕ}
  {R W : Loc → Prop} {N : Mem} {x : State T} {result : T → ℕ} {H : Thread → Prop}

/-- Run a path of atomic maxima without private writes, then finish from
any of its final thread states with a plain lane writing `W`. The final
lane may overwrite its own inputs. -/
theorem Path.last (path : Path P t w R x.mem N H (x.thread t) blank (result t))
    (fin : Set.Finite {s | H s})
    (tail : ∀ s, H s → ∃ z, Lane P t R x.mem N s z W ∧ halt P t z)
    (sep : ∀ l, W l → ¬w.owns l) (apart : ∀ l, w.owns l → ¬R l)
    (le : result t ≤ cap) :
    Run P (· = t) 0 w cap result R W x N := by
  let E := group P (· = t) 0 w R W cap
  let reach (v : State T) := ∃ a, w.Has v.mem a ∧ result t ≤ a ∧ a ≤ cap
  obtain ⟨k,hk⟩ := path.sound (W := blank) (fun _ => id) (fun _ a => a.elim)
    (fun _ a => a.elim) apart cap le blank (fun _ => id) 0
  have each : ∀ s, ∃ j, H s → ∀ u, Agreement (· = t) R ⟨fun _ => s,x.mem⟩ u → reach u →
      E.Bounded (Outcome P (· = t) w cap result W N) j u := by
    intro s
    by_cases hs : H s
    · obtain ⟨z,⟨j,hj⟩,stop⟩ := tail s hs
      refine ⟨j,fun _ u eq start => ?_⟩
      refine (Maximum.plain (w:=w.target) (K := reach) (cap := cap) (hj u eq) (fun _ => id) sep start ?_ ?_).map ?_
      · rintro _ _ agree ⟨a,ha,lo,hi⟩
        obtain ⟨b,hb,up,hi'⟩ := agree.2 a ha hi
        exact ⟨b,hb,lo.trans up,hi'⟩
      · rintro _ _ _ he ⟨a,ha,lo,hi⟩
        exact ⟨a,ha.same fun l hl => he.1.bytes l (fun hw => sep l hw hl),lo,hi⟩
      · rintro v ⟨ag,val⟩
        refine ⟨?_,?_,fun l hl => (ag.bytes l hl).symm⟩
        · rintro _ rfl
          exact (ag.threads _ rfl) ▸ stop
        · rintro _ rfl
          exact val
    · exact ⟨0,fun hs' => (hs hs').elim⟩
  choose budget later using each
  refine ⟨fin.toFinset.sup budget+k,?_⟩
  rintro u eq ⟨b,hb,hi⟩
  have first := (hk u ⟨(eq.threads _ rfl).symm,eq.bytes,fun _ a => a.elim,
    b,hb,Nat.zero_le _,hi⟩).protect (E := E) (K := fun _ => True) trivial rfl
    (fun _ => id) (fun _ _ _ _ a _ => a)
    (fun _ _ a => ⟨a.1.restrict (fun _ => id) (fun _ c => c.elim .inl (fun e => e.elim)),a.2⟩)
    (fun _ _ _ a => ⟨a.1.mono (fun _ => id) (fun _ => id)
      (fun _ c => c.imp (fun e => e.elim) id),a.2⟩)
    (fun _ _ _ => id) (fun _ _ _ _ => id)
  refine first.chain ?_ (fun _ => ⟨Agreement.refl _,Target.Grows.same (fun _ _ => rfl)⟩)
  rintro y ⟨mid,-⟩
  have value : reach y := by simpa only [Nat.zero_max] using! mid.value
  exact (later _ mid.lane y ⟨by rintro _ rfl; rfl,mid.input⟩ value).grow
    (Finset.le_sup (f := budget) (fin.mem_toFinset.mpr mid.lane))

end PtxSym.Block.Maximum
