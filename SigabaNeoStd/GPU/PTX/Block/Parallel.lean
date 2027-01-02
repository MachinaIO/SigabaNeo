import SigabaNeoStd.GPU.PTX.Memory

/-! # Composing bounded runs under arbitrary scheduling

Each step accepts every move of the specified participants. The environment
may change anything outside their footprint before each step, including before
the final observation. This allows the same proof to run in a larger grid.
-/

namespace PtxSym.Block

variable {X A : Type}

/-- A local proof obligation on a labelled transition system. -/
structure Rule (X A : Type) where
  edge : X → A → X → Prop
  permits : A → Prop
  rely : X → X → Prop
  effect : X → A → X → Prop

namespace Rule

variable {D E : Rule X A} {F H : X → Prop} {x : X} {k m : ℕ}

def Can (D : Rule X A) (x : X) : Prop := ∃ a y, D.permits a ∧ D.edge x a y

/-- A finite number of moves, with progress at every reachable prefix. -/
def Runs (D : Rule X A) (F : X → Prop) : ℕ → X → Prop
  | 0, x => ∀ y, D.rely x y → F y
  | k+1, x => ∀ y, D.rely x y → D.Can y ∧
      ∀ a z, D.permits a → D.edge y a z → D.effect y a z ∧ D.Runs F k z

theorem Runs.chain (h : D.Runs F k x) (later : ∀ y, F y → D.Runs H m y)
    (refl : ∀ y, D.rely y y) : D.Runs H (m+k) x := by
  induction k generalizing x with
  | zero => exact later x (h x (refl x))
  | succ k ih =>
    intro y hy
    obtain ⟨prog,step⟩ := h y hy
    refine ⟨prog, fun a z ha hz => ?_⟩
    exact ⟨(step a z ha hz).1, ih (step a z ha hz).2⟩

theorem Runs.map (h : D.Runs F k x) (post : ∀ y, F y → H y) : D.Runs H k x := by
  induction k generalizing x with
  | zero => exact fun y hy => post y (h y hy)
  | succ k ih =>
    intro y hy
    obtain ⟨prog,step⟩ := h y hy
    exact ⟨prog, fun a z ha hz => ⟨(step a z ha hz).1, ih (step a z ha hz).2⟩⟩

/-- Enlarging the schedule cannot introduce a new choice if every added
move requires a rendezvous with a participant still in this run. -/
theorem Runs.enlarge (h : D.Runs F k x)
    (edges : E.edge = D.edge)
    (allowed : ∀ a, D.permits a → E.permits a)
    (busy : ∀ y, D.Can y → ∀ a z, E.permits a → E.edge y a z → D.permits a)
    (rely : ∀ y z, E.rely y z → D.rely y z)
    (effect : ∀ y a z, D.effect y a z → E.effect y a z) :
    E.Runs F k x := by
  induction k generalizing x with
  | zero => exact fun y hy => h y (rely _ _ hy)
  | succ k ih =>
    intro y hy
    obtain ⟨prog,step⟩ := h y (rely _ _ hy)
    constructor
    · obtain ⟨a,z,ha,hz⟩ := prog
      exact ⟨a, z, allowed _ ha, edges.symm ▸ hz⟩
    · intro a z ha hz
      obtain ⟨hw,hr⟩ := step a z (busy y prog a z ha hz) (edges ▸ hz)
      exact ⟨effect _ _ _ hw, ih hr⟩

theorem Runs.stable (h : D.Runs F k x) {y : X} (hxy : D.rely x y)
    (trans : ∀ u v w, D.rely u v → D.rely v w → D.rely u w) :
    D.Runs F k y := by
  cases k <;> exact fun z hz => h z (trans x y z hxy hz)

variable {I : Type} [Fintype I] {ds : I → Rule X A}

/-- The subgroups partition the available moves. Every write respects
all other groups' assumptions. A completed group waits at a barrier or
has exited, so no additional local moves are enabled. -/
structure Split (D : Rule X A) (ds : I → Rule X A) (post : I → X → Prop) : Prop where
  edges : ∀ i, (ds i).edge = D.edge
  moves : ∀ a, D.permits a ↔ ∃ i, (ds i).permits a
  trans : ∀ i x y z, (ds i).rely x y → (ds i).rely y z → (ds i).rely x z
  frame : ∀ i x y, D.rely x y → (ds i).rely x y
  visible : ∀ i x a y, (ds i).effect x a y → D.effect x a y
  separate : ∀ i j, i ≠ j → ∀ x a y, (ds i).effect x a y → (ds j).rely x y
  stopped : ∀ i x, post i x → ¬ (ds i).Can x

theorem parallel {post : I → X → Prop} (h : Split D ds post)
    {budget : I → ℕ} (runs : ∀ i, (ds i).Runs (post i) (budget i) x) :
    D.Runs (fun y => ∀ i, post i y) (∑ i, budget i) x := by
  classical
  generalize eq : ∑ i, budget i = n
  induction n generalizing x budget with
  | zero =>
    intro y hr i
    have hi : budget i = 0 := Nat.eq_zero_of_le_zero (by
      rw [← eq]
      exact Finset.single_le_sum (f := budget) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have one := runs i
    rw [hi] at one
    exact one y (h.frame _ _ _ hr)
  | succ n ih =>
    intro y hr
    have ready (i : I) (hi : budget i ≠ 0) : (ds i).Can y := by
      have one := runs i
      cases he : budget i with
      | zero => exact False.elim (hi he)
      | succ k => rw [he] at one; exact (one y (h.frame _ _ _ hr)).1
    constructor
    · have : ∃ i, budget i ≠ 0 := by
        by_contra! hc
        simp [hc] at eq
      obtain ⟨i,hi⟩ := this
      obtain ⟨a,z,ha,hz⟩ := ready i hi
      exact ⟨a,z,(h.moves a).mpr ⟨i,ha⟩,h.edges i ▸ hz⟩
    · intro a z ha hz
      obtain ⟨i,hi⟩ := (h.moves a).mp ha
      have hz' : (ds i).edge y a z := by rw [h.edges i]; exact hz
      have one := runs i
      cases he : budget i with
      | zero =>
        rw [he] at one
        exact False.elim (h.stopped i y (one y (h.frame _ _ _ hr)) ⟨a,z,hi,hz'⟩)
      | succ j =>
        rw [he] at one
        obtain ⟨hw,after⟩ := (one y (h.frame _ _ _ hr)).2 a z hi hz'
        refine ⟨h.visible _ _ _ _ hw, ih (budget := Function.update budget i j) ?_ ?_⟩
        · intro u
          by_cases hu : u = i
          · subst u; simpa using after
          · rw [Function.update_of_ne hu]
            exact (runs u).stable (h.trans u _ _ _ (h.frame u _ _ hr)
              (h.separate _ _ (Ne.symm hu) _ _ _ hw)) (h.trans u)
        · have sum : ∑ u, budget u = ∑ u, (Function.update budget i j u + if u = i then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases hu : u = i
            · subst u; simp [he]
            · simp [hu]
          rw [sum, Finset.sum_add_distrib] at eq
          simpa using eq

end Rule
end PtxSym.Block
