import SigabaNeoStd.GPU.PTX.Block.MaximumGrid

namespace PtxSym.Block.Choice
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Groups whose number of local steps depends on the schedule. Every
schedule of a group stops within a common bound, with each thread in a
final condition and every owned byte at its specified value. -/

set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {g : T → Prop} {r : ℕ}
  {R W : Loc → Prop} {N : Mem} {x : State T} {H : T → Thread → Prop}

/-- Bounded progress of a group under all schedules and all environments
that preserve its threads and footprint. -/
def Run (P : Machine T) (g : T → Prop) (r : ℕ) (R W : Loc → Prop) (x : State T)
    (N : Mem) (H : T → Thread → Prop) :=
  ∃ k, ∀ u, Agreement g R x u →
    (rule P g r R W).Bounded
      (fun y => (∀ t, g t → H t (y.thread t)) ∧ ∀ l, W l → y.mem l = N l) k u

theorem Run.map {G : T → Thread → Prop} (h : Run P g r R W x N H)
    (f : ∀ t s, g t → H t s → G t s) : Run P g r R W x N G := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun u a => (hk u a).map fun _ e => ⟨fun t ht => f t _ ht (e.1 t ht),e.2⟩⟩

variable {I : Type} [Fintype I] {members : I → T → Prop} {reads writes : I → Loc → Prop}

/-- Groups without read/write or write/write races may interleave
arbitrarily. A finished thread has no move at this level. -/
theorem Run.parallel (parts : Partition g R W members reads writes)
    (idle : ∀ t s, g t → H t s → Waiting P r t s)
    (go : ∀ i, Run P (members i) r (reads i) (writes i) x N H) :
    Run P g r R W x N H := by
  let d i := rule P (members i) r (reads i) (writes i)
  let post i (y : State T) :=
    (∀ t, members i t → H t (y.thread t)) ∧ ∀ l, writes i l → y.mem l = N l
  have sub (i : I) (t : T) (ht : members i t) : g t := (parts.cover t).mpr ⟨i,ht⟩
  have subW (i : I) (l : Loc) (hl : writes i l) : W l := (parts.output l).mpr ⟨i,hl⟩
  have split : Rule.Split (rule P g r R W) d post := by
    constructor
    · exact fun _ => rfl
    · intro a
      change g a.1 ∧ level a.2 ≤ r ↔ ∃ i, members i a.1 ∧ level a.2 ≤ r
      rw [parts.cover,exists_and_right]
    · exact fun _ _ _ _ => Agreement.trans
    · exact fun i _ _ h => Agreement.restrict h (sub i)
        (fun l hl => hl.imp (parts.input i l) (subW i l))
    · exact fun i _ _ _ h => effect.mono h (sub i) (parts.input i) (subW i)
    · intro i j ne u a v step
      exact step.1.restrict (fun t hj hi => ne (parts.unique _ _ t hi hj))
        (fun l hj hi => ne (parts.conflict _ _ l hi hj))
    · rintro i u hu ⟨⟨t,a⟩,v,⟨ht,ha⟩,hn⟩
      exact Waiting.no_move (P := P) (r := r) (x := u) (t := t) (a := a)
        (idle t _ (sub i t ht) (hu.1 t ht)) ha hn
  unfold Run at go
  choose cost proof using go
  refine ⟨∑ i, cost i,fun u a => (split.bounded (budget := cost)
    (fun i => proof i u (a.restrict (sub i) (parts.input i)))).map ?_⟩
  intro z hz
  constructor
  · intro t ht
    obtain ⟨i,hi⟩ := (parts.cover t).mp ht
    exact (hz i).1 t hi
  · intro l hl
    obtain ⟨i,hi⟩ := (parts.output l).mp hl
    exact (hz i).2 _ hi

omit [Fintype I] in
/-- Before a group has finished, a larger rendezvous cannot pass it. -/
theorem Run.lift {r' : ℕ} (h : Run P g r R W x N H) (le : r ≤ r')
    (whole : ∀ t sc, g t → r < level (.meet sc) → level (.meet sc) ≤ r' →
      ∀ s, reached (P.env t) s sc → ∀ u, g u → part P sc t u) :
    Run P g r' R W x N H := by
  obtain ⟨k,run⟩ := h
  refine ⟨k,fun u eq => ((run u eq).protect (E := rule P g r' R W)
    (K := fun _ => True) trivial rfl (fun _ a => ⟨a.1,le_trans a.2 le⟩) ?_
    (fun _ _ => id) (fun _ _ _ => id) (fun _ _ _ => id) (fun _ _ _ _ => id)).map
    (fun _ e => e.1)⟩
  rintro v ⟨⟨t,a⟩,z,⟨ht,ha⟩,hn⟩ ⟨s,b⟩ y ⟨hs,hb⟩ hz
  refine ⟨hs,?_⟩
  change level b ≤ r
  by_contra! bad
  cases b with
  | single => exact Nat.not_lt_zero _ bad
  | meet sc =>
    have j := (hz.2.1 t (whole s sc hs bad hb _ (hz.2.1 s (part_self _ _ _)).2.1 t ht)).2.1
    have eq := Next.rank (t := t) (a := a) (x := v) (y := z) (P := P) hn j
    change level a ≤ r at ha
    rw [eq] at ha
    exact Nat.not_lt_of_le ha bad

omit [Fintype I] in
/-- A whole launch whose threads all halt executes under every schedule.
No byte outside the write set changes. -/
theorem Run.finish (run : Run P (fun _ => True) 2 R W (initial P) N H)
    (halts : ∀ t s, H t s → Maximum.halt P t s) :
    Maximum.Executes P W (fun y => ∀ l, W l → y.mem l = N l) := by
  obtain ⟨k,hk⟩ := run
  have h := hk (initial P) (.refl _)
  let D := rule P (fun _ => True) 2 (fun _ => True) W
  let frame (v : State T) := ∀ l, ¬W l → v.mem l = P.init l
  refine ⟨k,(h.protect (E := D) (K := frame) (fun _ _ => rfl) rfl
    (fun _ => id) (fun _ _ _ _ a _ => a) ?_ ?_ ?_ ?_).map ?_⟩
  · exact fun _ _ a => a.restrict (fun _ => id) (fun _ _ => .inl trivial)
  · exact fun _ _ _ a => effect.mono a (fun _ => id) (fun _ _ => trivial) (fun _ => id)
  · exact fun _ _ a b l hl => (a.bytes l (.inl trivial)).symm.trans (b l hl)
  · exact fun _ _ _ a b l hl => (a.1.bytes l hl).symm.trans (b l hl)
  · rintro y ⟨done,kept⟩
    exact ⟨fun t => halts t _ (done.1 t trivial),done.2,kept⟩

omit [Fintype I] in
/-- Independent lanes with disjoint outputs. A lane may read its own
output, and no lane reads or writes the output of another. -/
theorem lanes [Fintype T] {C : List PInstr} {reads writes : T → Loc → Prop}
    (code : ∀ t, (P.env t).code = C) (hi : independent C)
    (conflict : ∀ i j l, writes i l → reads j l ∨ writes j l → i = j)
    (runs : ∀ t, Run P (· = t) 0 (reads t) (writes t) (initial P) N (Maximum.halt P)) :
    Maximum.Executes P (fun l => ∃ t, writes t l)
      (fun y => ∀ t l, writes t l → y.mem l = N l) := by
  have parts : Partition (fun _ => True) (fun l => ∃ t, reads t l)
      (fun l => ∃ t, writes t l) (fun i t => t = i) reads writes :=
    ⟨fun t => ⟨fun _ => ⟨t,rfl⟩,fun _ => trivial⟩,fun _ _ _ a b => a.symm.trans b,
     fun i _ a => ⟨i,a⟩,fun _ => Iff.rfl,conflict⟩
  have run : Run P (fun _ => True) 0 (fun l => ∃ t, reads t l)
      (fun l => ∃ t, writes t l) (initial P) N (Maximum.halt P) :=
    Run.parallel parts (fun _ _ _ a => .inl a.1) runs
  have full := run.lift (r' := 2) (by decide)
    (fun t _ _ _ _ _ hs _ _ => (independent.not_reached hi (code t) hs).elim)
  exact (full.finish fun _ _ => id).map fun _ f t l a => f l ⟨t,a⟩

end PtxSym.Block.Choice
