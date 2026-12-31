import SigabaNeoStd.GPU.PTX.Block.Parallel

/-!
# Scheduling with different path lengths

The register written by an atomic instruction may depend on the schedule.
Subsequent instructions can therefore have different local step bounds.
Use the same split obligations as for exact lengths, allowing early exit.
-/

namespace PtxSym.Block.Rule

variable {X A : Type} {D E : Rule X A} {F H : X → Prop} {x y z : X} {k m : ℕ}

/-- A bounded run may finish early, with every continuation still covered. -/
inductive Bounded (D : Rule X A) (F : X → Prop) : ℕ → X → Prop
  | done {k : ℕ} {x : X} (finish : ∀ y, D.rely x y → F y) : Bounded D F k x
  | more {k : ℕ} {x : X} (enabled : ∀ y, D.rely x y → D.Can y)
      (safe : ∀ y, D.rely x y → ∀ a z, D.permits a → D.edge y a z → D.effect y a z)
      (go : ∀ y, D.rely x y → ∀ a z, D.permits a → D.edge y a z → Bounded D F k z) :
      Bounded D F (k+1) x

theorem Bounded.grow (h : D.Bounded F k x) (le : k ≤ m) : D.Bounded F m x := by
  induction h generalizing m with
  | done finish => exact .done finish
  | more enabled safe go ih =>
    cases m with
    | zero => omega
    | succ m =>
      exact .more enabled safe fun y hy a z ha hz => ih y hy a z ha hz (by omega)

theorem Bounded.map (h : D.Bounded F k x) (post : ∀ y, F y → H y) : D.Bounded H k x := by
  induction h with
  | done finish => exact .done fun y hy => post _ (finish _ hy)
  | more enabled safe go ih =>
    exact .more enabled safe ih

theorem Bounded.chain (h : D.Bounded F k x) (later : ∀ y, F y → D.Bounded H m y)
    (refl : ∀ y, D.rely y y) : D.Bounded H (m+k) x := by
  induction h with
  | done finish => exact (later _ (finish _ (refl _))).grow (Nat.le_add_right _ _)
  | more enabled safe go ih =>
    exact .more enabled safe ih

theorem Bounded.stable (h : D.Bounded F k x) (hxy : D.rely x y)
    (trans : ∀ u v w, D.rely u v → D.rely v w → D.rely u w) :
    D.Bounded F k y := by
  cases h with
  | done finish => exact .done fun z hz => finish _ (trans _ _ _ hxy hz)
  | more enabled safe go =>
    exact .more (fun z hz => enabled _ (trans _ _ _ hxy hz))
      (fun z hz => safe _ (trans _ _ _ hxy hz)) (fun z hz => go _ (trans _ _ _ hxy hz))

private theorem Bounded.unfold (h : D.Bounded F k x) :
    (∀ y, D.rely x y → F y) ∨ (0 < k ∧ ∀ y, D.rely x y → D.Can y ∧
      ∀ a z, D.permits a → D.edge y a z → D.effect y a z ∧ D.Bounded F (k-1) z) := by
  cases h with
  | done finish => exact .inl finish
  | more enabled safe go => exact .inr ⟨Nat.zero_lt_succ _,fun y hy =>
      ⟨enabled y hy,fun a z ha hz => ⟨safe y hy a z ha hz,go y hy a z ha hz⟩⟩⟩

theorem Bounded.step (h : ∀ y, D.rely x y → D.Can y ∧
    ∀ a z, D.permits a → D.edge y a z → D.effect y a z ∧ D.Bounded F k z) :
    D.Bounded F (k+1) x :=
  .more (fun y hy => (h y hy).1) (fun y hy a z ha hz => ((h y hy).2 a z ha hz).1)
    (fun y hy a z ha hz => ((h y hy).2 a z ha hz).2)

/-- An exact step count also bounds every execution. -/
theorem Runs.bounded (h : D.Runs F k x) : D.Bounded F k x := by
  induction k generalizing x with
  | zero => exact .done h
  | succ k ih =>
    exact .step fun y hy => ⟨(h y hy).1,fun a z ha hz =>
      ⟨((h y hy).2 a z ha hz).1,ih ((h y hy).2 a z ha hz).2⟩⟩

variable {I : Type} [Fintype I] {ds : I → Rule X A}

theorem Split.bounded {post : I → X → Prop} (h : Split D ds post)
    {budget : I → ℕ} (runs : ∀ i, (ds i).Bounded (post i) (budget i) x) :
    D.Bounded (fun y => ∀ i, post i y) (∑ i, budget i) x := by
  classical
  generalize eq : ∑ i, budget i = n
  induction n generalizing x budget with
  | zero =>
    refine .done fun y hr i => ?_
    have hi : budget i ≤ 0 := by
      rw [← eq]
      exact Finset.single_le_sum (f := budget) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact ((runs i).unfold.resolve_right (fun a => Nat.not_lt_of_ge hi a.1)) _ (h.frame i x y hr)
  | succ n ih =>
    by_cases done : ∀ i y, (ds i).rely x y → post i y
    · exact .done fun y hy i => done i y (h.frame i x y hy)
    refine .step fun y hr => ⟨?_,?_⟩
    · obtain ⟨i,hi⟩ := not_forall.mp done
      obtain ⟨a,z,ha,hz⟩ := ((((runs i).unfold.resolve_left hi).2 y (h.frame i x y hr))).1
      exact ⟨a,z,(h.moves a).mpr ⟨i,ha⟩,h.edges i ▸ hz⟩
    · intro a z ha hz
      obtain ⟨i,hi⟩ := (h.moves a).mp ha
      have hz' : (ds i).edge y a z := by rw [h.edges i]; exact hz
      have hy := h.frame i x y hr
      obtain ⟨pos,step⟩ := (runs i).unfold.resolve_left
        (fun stop => h.stopped i y (stop y hy) ⟨a,z,hi,hz'⟩)
      obtain ⟨hw,after⟩ := (step y hy).2 a z hi hz'
      refine ⟨h.visible _ _ _ _ hw, ih (budget := Function.update budget i (budget i-1)) ?_ ?_⟩
      · intro u
        by_cases hu : u = i
        · subst u; simpa using after
        · rw [Function.update_of_ne hu]
          exact (runs u).stable (h.trans u _ _ _ (h.frame u _ _ hr)
            (h.separate _ _ (Ne.symm hu) _ _ _ hw)) (h.trans u)
      · have sum : ∑ u, budget u =
          ∑ u, (Function.update budget i (budget i-1) u + if u = i then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hu : u = i
          · subst u; simp [Nat.sub_add_cancel pos]
          · simp [hu]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at sum
        exact Nat.succ.inj (sum.symm.trans eq)

end PtxSym.Block.Rule
