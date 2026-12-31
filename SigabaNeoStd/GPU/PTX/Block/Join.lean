import SigabaNeoStd.GPU.PTX.Block.Schedule

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T I : Type} {P : Machine T}
  {g : T → Prop} {r : ℕ} {R S W U : Loc → Prop} {x y : State T}

/-- A thread has left this level of the schedule when it has either
exited or reached a barrier belonging to its enclosing group. -/
def Waiting (P : Machine T) (r : ℕ) (t : T) (s : Thread) : Prop :=
  s.pc = (P.env t).code.length ∨ ∃ sc, r < level (.meet sc) ∧ reached (P.env t) s sc

theorem reached.unique {e : Env Reg Loc} {s : Thread} {a b : Scope}
    (ha : reached e s a) (hb : reached e s b) : a = b := by
  cases a <;> cases b <;> first
  | rfl
  | (simp only [reached] at ha hb; rw [ha] at hb; cases hb)
  | (simp only [reached] at ha hb; rw [hb] at ha; cases ha)
  | (simp only [reached] at ha hb
     split at ha <;> first
     | contradiction
     | (rename_i eq;rw [eq] at hb;exact congrArg Scope.exchange
          (Span.mask_inj (Option.some.inj (ha.symm.trans hb)))))

theorem Next.rank {t : T} {a : Move} {sc : Scope} (h : Next P x (t,a) y)
    (s : reached (P.env t) (x.thread t) sc) : a = .meet sc := by
  cases a with
  | single => exact False.elim (h.1 _ s)
  | meet a => exact congrArg _ (((h.2.1 t (part_self _ _ _)).2.1).unique s)

theorem Waiting.no_move {t : T} {a : Move} (h : Waiting P r t (x.thread t))
    (ha : level a ≤ r) (hn : Next P x (t,a) y) : False := by
  rcases h with h | ⟨sc,hsc,hs⟩
  · have hem : (P.env t).code[(x.thread t).pc]? = none := List.getElem?_eq_none h.ge
    cases a with
    | single rec =>
      have v := hn.2.1
      simp [Valid, hem] at v
    | meet sc =>
      have v := (hn.2.1 t (part_self _ _ _)).2.1
      cases sc <;> simp [reached,hem] at v
  · exact (Nat.not_lt_of_le (hn.rank hs ▸ ha)) hsc

/-- A decomposition into groups with no read/write or write/write races.
The split may be by block, warp or a single thread. -/
structure Partition (g : T → Prop) (R W : Loc → Prop)
    (members : I → T → Prop) (reads writes : I → Loc → Prop) : Prop where
  cover : ∀ t, g t ↔ ∃ i, members i t
  unique : ∀ i j t, members i t → members j t → i = j
  input : ∀ i l, reads i l → R l
  output : ∀ l, W l ↔ ∃ i, writes i l
  conflict : ∀ i j l, writes i l → reads j l ∨ writes j l → i = j

theorem Spec.parallel [Fintype I] {members : I → T → Prop} {reads writes : I → Loc → Prop}
    (split : Partition g R W members reads writes)
    (parts : ∀ i, Spec P (members i) r (reads i) (writes i) x y)
    (idle : ∀ t, g t → Waiting P r t (y.thread t)) :
    Spec P g r R W x y := by
  have sub (i : I) (t : T) (ht : members i t) : g t := (split.cover t).mpr ⟨i,ht⟩
  have subW (i : I) (l : Loc) (hl : writes i l) : W l := (split.output l).mpr ⟨i,hl⟩
  let d := fun i => rule P (members i) r (reads i) (writes i)
  let post := fun i => Agreement (members i) (writes i) y
  have ok : Rule.Split (rule P g r R W) d post := by
    constructor
    · exact fun _ => rfl
    · intro a
      change g a.1 ∧ level a.2 ≤ r ↔ ∃ i, members i a.1 ∧ level a.2 ≤ r
      rw [split.cover, exists_and_right]
    · exact fun _ _ _ _ => Agreement.trans
    · exact fun i _ _ h => Agreement.restrict h (sub i)
        (fun l hl => hl.imp (split.input i l) (subW i l))
    · exact fun i _ _ _ h => effect.mono h (sub i) (split.input i) (subW i)
    · intro i j ne u a v step
      exact step.1.restrict (fun t hj hi => ne (split.unique _ _ t hi hj))
        (fun l hj hi => ne (split.conflict _ _ l hi hj))
    · rintro i u hu ⟨⟨t,a⟩,v,⟨ht,ha⟩,hn⟩
      have hw := idle t (sub i t ht)
      rw [hu.threads t ht] at hw
      exact hw.no_move ha hn
  unfold Spec at parts
  choose k runs using parts
  refine ⟨∑ i, k i, fun v hv => ?_⟩
  have all := Rule.parallel (x := v) (budget := k) ok
    (fun i => runs i v (hv.restrict (sub i) (split.input i)))
  apply all.map
  intro u hu
  constructor
  · intro t ht
    obtain ⟨i,hi⟩ := (split.cover _).mp ht
    exact (hu i).threads t hi
  · intro l hl
    obtain ⟨i,hi⟩ := (split.output _).mp hl
    exact (hu i).bytes l hi

/-- Before a group has finished, a larger rendezvous cannot pass it. -/
theorem Spec.lift (h : Spec P g r R W x y) {r' : ℕ} (le : r ≤ r')
    (whole : ∀ t sc, g t → r < level (.meet sc) → level (.meet sc) ≤ r' →
      ∀ s, reached (P.env t) s sc → ∀ u, g u → part P sc t u) :
    Spec P g r' R W x y := by
  obtain ⟨k,run⟩ := h
  refine ⟨k, fun v hv => (run v hv).enlarge rfl
    (fun _ ha => ⟨ha.1,le_trans ha.2 le⟩) ?_ (fun _ _ => id) (fun _ _ _ => id)⟩
  rintro u ⟨⟨t,a⟩,v,⟨ht,ha⟩,hn⟩ ⟨s,b⟩ z ⟨hs,hb⟩ hz
  refine ⟨hs,?_⟩
  change level b ≤ r
  by_contra! bad
  cases b with
  | single => exact Nat.not_lt_zero _ bad
  | meet sc =>
    have j := (hz.2.1 t (whole s sc hs bad hb _ (hz.2.1 s (part_self _ _ _)).2.1 t ht)).2.1
    have eq := Next.rank (t := t) (a := a) (x := u) (y := v) (P := P) hn j
    change level a ≤ r at ha
    rw [eq] at ha
    exact Nat.not_lt_of_le ha bad

def advance (x : State T) : State T := ⟨fun t => resume (x.thread t), x.mem⟩

/-- The barrier has to be enabled by all of the named participants.
The representative selected by the scheduler has no effect on the result. -/
theorem resumeAt.plain {sc : Scope} (simple : sc = .warp ∨ sc = .cta)
    {t : T} {s : Thread} : resumeAt P x t sc s ↔ s = resume (x.thread t) := by
  rcases simple with rfl | rfl <;> rfl

theorem barrier (sc : Scope) (simple : sc = .warp ∨ sc = .cta) (existsMember : ∃ t, g t)
    (members : ∀ t, g t → ∀ u, part P sc t u ↔ g u)
    (hr : level (.meet sc) ≤ r)
    (ready : ∀ t, g t → (x.thread t).fault = false ∧ reached (P.env t) (x.thread t) sc) :
    Spec P g r (fun _ => False) (fun _ => False) x (advance x) := by
  classical
  refine ⟨1, fun v hv u hu => ?_⟩
  have before := hv.trans (Agreement.restrict hu (fun _ => id) (fun _ h => h.elim))
  constructor
  · obtain ⟨t,ht⟩ := existsMember
    let w : State T := ⟨fun i => if g i then resume (u.thread i) else u.thread i, u.mem⟩
    refine ⟨(t,.meet sc),w,⟨ht,hr⟩,rfl,?_,?_⟩
    · intro i hi
      have h := (members _ ht _).mp hi
      have e := ready i h
      rw [before.threads i h] at e
      exact ⟨e.1,e.2,by rw [resumeAt.plain simple];exact ite_eq_left h⟩
    · intro i hi
      exact ite_eq_right (mt (members _ ht _).mpr hi)
  · rintro ⟨t,a⟩ z ⟨ht,_⟩ hz
    have h := (ready t ht).2
    rw [before.threads t ht] at h
    have eq := Next.rank (t := t) (a := a) (P := P) (x := u) (y := z) hz h
    subst a
    refine ⟨⟨⟨fun i hi => (hz.2.2 i (mt (members _ ht _).mp hi)).symm,
      fun _ _ => congrFun hz.1.symm _⟩, trivial⟩, ?_⟩
    intro w hw
    refine ⟨fun i hi => ?_,fun _ hfalse => hfalse.elim⟩
    have e := (hz.2.1 _ ((members _ ht _).mpr hi)).2.2
    rw [resumeAt.plain simple] at e
    exact (congrArg resume (before.threads _ hi)).trans (e.symm.trans (hw.threads _ hi))

end PtxSym.Block
