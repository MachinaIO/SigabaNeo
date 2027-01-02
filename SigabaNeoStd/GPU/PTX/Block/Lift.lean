import SigabaNeoStd.GPU.PTX.Block.Join

/-! # Lifting a group past a rendezvous it only meets at its end

`Spec.lift` asks for whole-group coverage at every state in which a member
may wait at a larger rendezvous. A member waiting there cannot move below
that level, so it is still waiting in the final state. Coverage is therefore
needed only for the terminal rendezvous of the group. -/

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {X A : Type} {D E : Rule X A} {F : X → Prop}

/-- `Rule.Runs.enlarge` where the added moves may be excluded using the
whole remaining run of the smaller schedule, not only its next move. -/
theorem Rule.Runs.enlargeRun {k : ℕ} {x : X} (h : D.Runs F k x)
    (edges : E.edge = D.edge)
    (allowed : ∀ a, D.permits a → E.permits a)
    (busy : ∀ m y, D.Runs F (m+1) y → ∀ a z, E.permits a → E.edge y a z → D.permits a)
    (rely : ∀ y z, E.rely y z → D.rely y z)
    (trans : ∀ u v w, D.rely u v → D.rely v w → D.rely u w)
    (effect : ∀ y a z, D.effect y a z → E.effect y a z) :
    E.Runs F k x := by
  induction k generalizing x with
  | zero => exact fun y hy => h y (rely _ _ hy)
  | succ k ih =>
    intro y hy
    have here := h.stable (rely _ _ hy) trans
    obtain ⟨prog,step⟩ := h y (rely _ _ hy)
    constructor
    · obtain ⟨a,z,ha,hz⟩ := prog
      exact ⟨a, z, allowed _ ha, edges.symm ▸ hz⟩
    · intro a z ha hz
      obtain ⟨hw,hr⟩ := step a z (busy k y here a z ha hz) (edges ▸ hz)
      exact ⟨effect _ _ _ hw, ih hr⟩

variable {T : Type} {P : Machine T}
  {g : T → Prop} {r : ℕ} {R W : Loc → Prop} {x y : State T}

/-- A move below the level of a rendezvous leaves a thread waiting there. -/
theorem Next.keeps {t s : T} {a : Move} {sc : Scope} (h : Next P x (t,a) y)
    (ha : level a < level (.meet sc)) (hs : reached (P.env s) (x.thread s) sc) :
    y.thread s = x.thread s := by
  classical
  cases a with
  | single rec =>
    by_cases e : s = t
    · subst e
      exact False.elim (h.1 _ hs)
    · exact h.2.2.2 s e
  | meet sc' =>
    by_cases hp : part P sc' t s
    · have e := ((h.2.1 s hp).2.1).unique hs
      subst e
      exact False.elim (Nat.lt_irrefl _ ha)
    · exact h.2.2 s hp

/-- A member waiting above the rank of a run waits there in its result. -/
theorem Rule.Runs.waits {k : ℕ} {u : State T} {s : T} {sc : Scope}
    (h : (rule P g r R W).Runs (Agreement g W y) k u) (hs : g s)
    (hr : r < level (.meet sc)) (at' : reached (P.env s) (u.thread s) sc) :
    reached (P.env s) (y.thread s) sc := by
  induction k generalizing u with
  | zero =>
    have e : y.thread s = u.thread s :=
      (h u (Agreement.refl u : Agreement g (fun l => R l ∨ W l) u u)).threads s hs
    rw [e]
    exact at'
  | succ k ih =>
    obtain ⟨⟨⟨t,a⟩,z,ha,hz⟩,step⟩ :=
      h u (Agreement.refl u : Agreement g (fun l => R l ∨ W l) u u)
    have lt : level a < level (.meet sc) := Nat.lt_of_le_of_lt ha.2 hr
    refine ih (step (t,a) z ha hz).2 ?_
    rw [Next.keeps (P := P) hz lt at']
    exact at'

/-- `Spec.lift` with whole-group coverage required only where a member is
left waiting in the final state. The group may be any subset of a scope. -/
theorem Spec.liftLast (h : Spec P g r R W x y) {r' : ℕ} (le : r ≤ r')
    (whole : ∀ t sc, g t → r < level (.meet sc) → level (.meet sc) ≤ r' →
      reached (P.env t) (y.thread t) sc → ∀ u, g u → part P sc t u) :
    Spec P g r' R W x y := by
  obtain ⟨k,run⟩ := h
  refine ⟨k, fun v hv => (run v hv).enlargeRun rfl
    (fun _ ha => ⟨ha.1,le_trans ha.2 le⟩) ?_ (fun _ _ => id)
    (fun _ _ _ => Agreement.trans) (fun _ _ _ => id)⟩
  rintro m u left ⟨s,b⟩ z ⟨hs,hb⟩ hz
  refine ⟨hs,?_⟩
  change level b ≤ r
  by_contra! bad
  cases b with
  | single => exact Nat.not_lt_zero _ bad
  | meet sc =>
    have here := (hz.2.1 s (part_self _ _ _)).2.1
    have all := whole s sc hs bad hb (left.waits hs bad here)
    obtain ⟨⟨t,a⟩,v,⟨ht,ha⟩,hn⟩ :=
      (left u (Agreement.refl u : Agreement g (fun l => R l ∨ W l) u u)).1
    have eq := Next.rank (t := t) (a := a) (x := u) (y := v) (P := P) hn
      (hz.2.1 t (all t ht)).2.1
    change level a ≤ r at ha
    rw [eq] at ha
    exact Nat.not_lt_of_le ha bad

/-- A group of single steps passes any rendezvous that covers it at its end. -/
theorem Spec.liftFinal (h : Spec P g 0 R W x y) (r' : ℕ)
    (whole : ∀ t sc, g t → level (.meet sc) ≤ r' →
      reached (P.env t) (y.thread t) sc → ∀ u, g u → part P sc t u) :
    Spec P g r' R W x y :=
  h.liftLast (Nat.zero_le _) (fun t sc ht _ => whole t sc ht)

end PtxSym.Block
