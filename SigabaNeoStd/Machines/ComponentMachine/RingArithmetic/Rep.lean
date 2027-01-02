import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Loops
import SigabaNeoStd.Machines.ComponentMachine.Time

/-!
# Products of unary numbers

`rep A B C D b` appends `b^(|A| |B|)` to `D`, consuming `A`, through a blank counter `C`
(`run_rep`, `cnt_rep`, `maxLe_rep`). The arithmetic machines build their zero words and counters
of `N K`, `n N K` and `n N` cells with it from unary parameters. (The same blocks appear in the
sampler machines, `Sampler.Blocks`; they are restated here to keep the arithmetic machines
independent of them.)
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

variable {k : ℕ}

/-! ### Stage loops -/
theorem tailAt_update' (i : Fin k) (s : Store k) (w : List Bool) :
    tailAt i (Function.update s i w) = Function.update s i w.tail := by
  rw [tailAt, Function.update_self, Function.update_idem]

theorem iter_stage (C : Fin k) (body : Prog k) (G : ℕ → Store k) (X : List Bool)
    (hstep : ∀ j < X.length, ∀ w, run body (Function.update (G j) C w) =
      Function.update (G (j + 1)) C w) :
    ∀ j ≤ X.length, (roundStep C body)^[j] (Function.update (G 0) C X) =
      Function.update (G j) C (X.drop j) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), roundStep, tailAt_update', List.tail_drop]
    exact hstep j (by omega) _

/-- **A loop through stage stores.** -/
theorem run_stage (C : Fin k) (body : Prog k) (G : ℕ → Store k) (X : List Bool)
    (hstep : ∀ j < X.length, ∀ w, run body (Function.update (G j) C w) =
      Function.update (G (j + 1)) C w) :
    run (.loop C body) (Function.update (G 0) C X) = Function.update (G X.length) C [] := by
  rw [run_loop_roundStep, Function.update_self, iter_stage C body G X hstep _ le_rfl,
    List.drop_length]

/-- The steps of a loop through stage stores whose rounds all cost `R`. -/
theorem cnt_stage (M : ℕ) (C : Fin k) (body : Prog k) (G : ℕ → Store k) (X : List Bool) (R : ℕ)
    (hstep : ∀ j < X.length, ∀ w, run body (Function.update (G j) C w) =
      Function.update (G (j + 1)) C w)
    (hR : ∀ j < X.length, ∀ w, cnt M body (Function.update (G j) C w) = R) :
    cnt M (.loop C body) (Function.update (G 0) C X) =
      1 + if X = [] then 1 else X.length * (2 * M + 4 + R) := by
  have := cnt_loop_const M C body (Function.update (G 0) C X) (R := R) fun j hj => by
    rw [Function.update_self] at hj
    rw [iter_stage C body G X hstep j hj.le, tailAt_update']
    exact hR j hj _
  rw [this, Function.update_self]

/-- A loop through stage stores stays below `M` when every stage does. -/
theorem maxLe_stage (M : ℕ) (C : Fin k) (body : Prog k) (G : ℕ → Store k) (X : List Bool)
    (hstep : ∀ j < X.length, ∀ w, run body (Function.update (G j) C w) =
      Function.update (G (j + 1)) C w)
    (hX : X.length ≤ M) (hG : ∀ j < X.length, maxLen (G j) ≤ M)
    (hB : ∀ j < X.length, ∀ w, w.length ≤ M → MaxLe M body (Function.update (G j) C w)) :
    MaxLe M (.loop C body) (Function.update (G 0) C X) := by
  intro j hj
  rw [Function.update_self] at hj
  rw [iter_stage C body G X hstep j hj.le, tailAt_update']
  refine ⟨maxLen_update_le _ _ _ (hG j hj) (by simp; omega), hB j hj _ (by simp; omega)⟩

theorem maxLe_mono' {M M' : ℕ} (hm : M ≤ M') : ∀ {p : Prog k} {s : Store k}, MaxLe M p s →
    MaxLe M' p s
  | .prim _, _, h => le_trans h hm
  | .coin _, _, h => le_trans h hm
  | .seq _ _, _, h => ⟨maxLe_mono' hm h.1, maxLe_mono' hm h.2⟩
  | .ifBlank i _ _, s, h => by
    simp only [MaxLe] at h ⊢; split_ifs at h ⊢ <;> exact maxLe_mono' hm h
  | .ifBit i _ _, s, h => by
    simp only [MaxLe] at h ⊢; split_ifs at h ⊢ <;> exact maxLe_mono' hm h
  | .loop _ _, _, h => fun j hj => ⟨(h j hj).1.trans hm, maxLe_mono' hm (h j hj).2⟩

theorem ite_nil_le (l : List Bool) (R : ℕ) :
    (if l = [] then 1 else l.length * R) ≤ l.length * R + 1 := by
  split_ifs <;> omega

theorem le_ite_nil (l : List Bool) (R : ℕ) :
    l.length * R ≤ (if l = [] then 1 else l.length * R) := by
  split_ifs with h
  · subst h; simp
  · exact le_rfl

/-! ### Filling -/

/-- `D := D ++ b^|C|`, consuming `C`. -/
def fill (C D : Fin k) (b : Bool) : Prog k := .loop C (.prim (.snoc D b))

theorem fill_step {C D : Fin k} (hCD : C ≠ D) (b : Bool) (X : Store k) (j : ℕ) (v : List Bool) :
    run (.prim (.snoc D b)) (Function.update (Function.update X D (X D ++ List.replicate j b)) C v) =
      Function.update (Function.update X D (X D ++ List.replicate (j + 1) b)) C v := by
  funext t
  by_cases ht : t = D
  · subst ht
    simp [run_prim, Prim.apply, Function.update_of_ne hCD.symm, List.replicate_succ']
  · by_cases ht' : t = C
    · subst ht'; simp [run_prim, Prim.apply, ht]
    · simp [run_prim, Prim.apply, ht, ht']

theorem run_fill' {C D : Fin k} (hCD : C ≠ D) (b : Bool) (X : Store k) (w : List Bool) :
    run (fill C D b) (Function.update X C w) =
      Function.update (Function.update X D (X D ++ List.replicate w.length b)) C [] := by
  have h := run_stage C (.prim (.snoc D b))
    (fun j => Function.update X D (X D ++ List.replicate j b)) w (fun j _ v => fill_step hCD b X j v)
  simp only [List.replicate_zero, List.append_nil, Function.update_eq_self] at h
  exact h

theorem cnt_fill (M : ℕ) (C D : Fin k) (b : Bool) (s : Store k) :
    cnt M (fill C D b) s = 1 + if s C = [] then 1 else (s C).length * (4 * M + 9) := by
  rw [fill, cnt_loop_const M C _ s (R := 2 * (M + 1) + 3) fun _ _ => rfl]
  congr 2; ring

theorem maxLe_fill {M : ℕ} {C D : Fin k} (hCD : C ≠ D) (b : Bool) (X : Store k) (w : List Bool)
    (hX : maxLen X ≤ M) (hw : w.length ≤ M) (hD : (X D).length + w.length ≤ M) :
    MaxLe M (fill C D b) (Function.update X C w) := by
  have e : Function.update X C w =
      Function.update ((fun j => Function.update X D (X D ++ List.replicate j b)) 0) C w := by
    simp
  rw [e]
  refine maxLe_stage M C _ _ w (fun j _ v => fill_step hCD b X j v) hw
    (fun j hj => maxLen_update_le _ _ _ hX (by simp; omega)) fun j hj v hv => ?_
  show maxLen _ ≤ M
  exact maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hX (by simp; omega)) hv

/-! ### Repetition -/

/-- `D := D ++ b^(|A| |B|)`, consuming `A`, through the blank counter `C`. -/
def rep (A B C D : Fin k) (b : Bool) : Prog k := .loop A (.seq (.prim (.copy C B)) (fill C D b))

section Rep

variable {A B C D : Fin k}

/-- The stages of `rep`. -/
def repG (s : Store k) (B D : Fin k) (b : Bool) (j : ℕ) : Store k :=
  Function.update s D (s D ++ List.replicate (j * (s B).length) b)

theorem rep_step (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D)
    (hCD : C ≠ D) (b : Bool) (s : Store k) (hC : s C = []) (j : ℕ) (w : List Bool) :
    run (.seq (.prim (.copy C B)) (fill C D b)) (Function.update (repG s B D b j) A w) =
      Function.update (repG s B D b (j + 1)) A w := by
  have e : run (.prim (.copy C B)) (Function.update (repG s B D b j) A w) =
      Function.update (Function.update (repG s B D b j) A w) C (s B) := by
    simp [repG, Function.update_of_ne hAB.symm, Function.update_of_ne hBD]
  rw [run_seq, e, run_fill' hCD]
  funext t
  by_cases h1 : t = C
  · subst h1; simp [repG, Function.update_of_ne hAC.symm, Function.update_of_ne hCD, hC]
  · by_cases h2 : t = D
    · subst h2
      simp only [repG, h1, Function.update_of_ne hAD.symm, Function.update_of_ne hCD.symm,
        Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne, List.length_cons]
      rw [Nat.add_mul, List.replicate_add, List.append_assoc, one_mul]
    · by_cases h3 : t = A
      · subst h3; simp [repG, h1, h2]
      · simp [repG, h1, h2, h3]

/-- **Repetition**: `D := D ++ b^(|A| |B|)`; `A` ends blank. -/
theorem run_rep (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D)
    (hCD : C ≠ D) (b : Bool) (s : Store k) (hC : s C = []) :
    run (rep A B C D b) s = Function.update (Function.update s D
      (s D ++ List.replicate ((s A).length * (s B).length) b)) A [] := by
  have e : s = Function.update (repG s B D b 0) A (s A) := by simp [repG]
  have h := run_stage A _ (repG s B D b) (s A) fun j _ w => rep_step hAB hAC hAD hBC hBD hCD b s hC j w
  rw [← e] at h
  rw [rep, h]
  rfl

theorem cnt_rep (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D)
    (hCD : C ≠ D) (b : Bool) (M : ℕ) (s : Store k) (hC : s C = []) :
    cnt M (rep A B C D b) s = 1 + if s A = [] then 1 else (s A).length * (2 * M + 4 +
      (2 * M + 3 + (1 + if s B = [] then 1 else (s B).length * (4 * M + 9)))) := by
  have e : s = Function.update (repG s B D b 0) A (s A) := by simp [repG]
  have h := cnt_stage M A _ (repG s B D b) (s A)
    (2 * M + 3 + (1 + if s B = [] then 1 else (s B).length * (4 * M + 9)))
    (fun j _ w => rep_step hAB hAC hAD hBC hBD hCD b s hC j w) fun j _ w => by
      show 2 * M + 3 + cnt M (fill C D b) _ = _
      rw [cnt_fill]
      simp [repG, Function.update_of_ne hAB.symm, Function.update_of_ne hBD,
        Function.update_of_ne hBC]
  rw [← e] at h
  exact h

theorem maxLe_rep (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D)
    (hCD : C ≠ D) (b : Bool) {M : ℕ} (s : Store k) (hC : s C = []) (hs : maxLen s ≤ M)
    (hD : (s D).length + (s A).length * (s B).length ≤ M) :
    MaxLe M (rep A B C D b) s := by
  have e : s = Function.update (repG s B D b 0) A (s A) := by simp [repG]
  have hA := (length_le_maxLen s A).trans hs
  have hB := (length_le_maxLen s B).trans hs
  have hG : ∀ j ≤ (s A).length, maxLen (repG s B D b j) ≤ M := fun j hj =>
    maxLen_update_le _ _ _ hs (by
      simp only [List.length_append, List.length_replicate]
      have := Nat.mul_le_mul_right (s B).length hj
      omega)
  rw [e]
  refine maxLe_stage M A _ _ (s A) (fun j _ w => rep_step hAB hAC hAD hBC hBD hCD b s hC j w) hA
    (fun j hj => hG j hj.le) fun j hj w hw => ?_
  refine ⟨maxLen_update_le _ _ _ (hG j hj.le) hw, ?_⟩
  have e2 : run (.prim (.copy C B)) (Function.update (repG s B D b j) A w) =
      Function.update (Function.update (repG s B D b j) A w) C (s B) := by
    simp [repG, Function.update_of_ne hAB.symm, Function.update_of_ne hBD]
  rw [e2]
  refine maxLe_fill hCD b _ _ (maxLen_update_le _ _ _ (hG j hj.le) hw) hB ?_
  simp only [repG, Function.update_of_ne hCD.symm, Function.update_of_ne hAD.symm,
    Function.update_self, List.length_append, List.length_replicate]
  have := Nat.mul_le_mul_right (s B).length (show j + 1 ≤ (s A).length by omega)
  rw [Nat.add_mul] at this
  omega

end Rep

end SigabaNeo.ComponentMachines.RingArithmetic
