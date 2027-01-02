import SigabaNeoStd.GPU.PTX.Block.MaximumGroup

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Concurrent groups have disjoint ordinary writes. Only the tracked
maximum can appear in more than one write set. -/

set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {t : T} {α : Type} [SemilatticeSup α] {w : Target α} {g : T → Prop} {r : ℕ} {cap : α}
  {R W S U : Loc → Prop} {M N : Mem} {x y : State T} {result : T → α}

variable {I : Type} [Fintype I] {members : I → T → Prop} {reads writes : I → Loc → Prop}

theorem Run.parallel (parts : Partition g R W members reads writes)
    (sep : ∀ l, w.owns l → ¬(R l ∨ W l))
    (go : ∀ i, Run P (members i) r w cap result (reads i) (writes i) x N) :
    Run P g r w cap result R W x N := by
  let d i := group P (members i) r w (reads i) (writes i) cap
  let post i := Outcome P (members i) w cap result (writes i) N
  have sub (i : I) (t : T) (ht : members i t) : g t := (parts.cover t).mpr ⟨i,ht⟩
  have subW (i : I) (l : Loc) (hl : writes i l) : W l := (parts.output l).mpr ⟨i,hl⟩
  have split : Rule.Split (group P g r w R W cap) d post := by
    constructor
    · exact fun _ => rfl
    · intro a
      change g a.1 ∧ level a.2 ≤ r ↔ ∃ i, members i a.1 ∧ level a.2 ≤ r
      rw [parts.cover,exists_and_right]
    · exact fun _ _ _ _ h b => ⟨h.1.trans b.1,h.2.trans b.2⟩
    · exact fun i _ _ h => ⟨h.1.restrict (sub i)
        (fun l hl => hl.imp (parts.input i l) (subW i l)),h.2⟩
    · exact fun i _ _ _ h => ⟨h.1.mono (sub i) (fun _ => id)
        (fun l hl => hl.imp (subW i l) id),h.2⟩
    · intro i j ne u a v step
      refine ⟨step.1.1.restrict (fun t hj hi => ne (parts.unique _ _ t hi hj)) ?_,step.2⟩
      rintro l hj (hi|own)
      · exact ne (parts.conflict _ _ l hi hj)
      · exact sep _ own (hj.imp (parts.input j l) (subW j l))
    · rintro i u hu ⟨⟨t,a⟩,v,⟨ht,ha⟩,hn⟩
      exact Waiting.no_move (P := P) (r := r) (x := u) (t := t) (a := a)
        (.inl (hu.finished _ ht).1) ha hn
  unfold Run at go
  choose cost proof using go
  refine ⟨∑ i, cost i,fun u a b => (split.bounded (budget := cost)
    (fun i => proof i u (a.restrict (sub i) (parts.input i)) b)).map ?_⟩
  intro z hz
  constructor
  · intro t ht
    obtain ⟨i,hi⟩ := (parts.cover t).mp ht
    exact (hz i).finished t hi
  · intro t ht
    obtain ⟨i,hi⟩ := (parts.cover t).mp ht
    exact (hz i).lower t hi
  · intro l hl
    obtain ⟨i,hi⟩ := (parts.output l).mp hl
    exact (hz i).stores _ hi

end PtxSym.Block.Maximum
