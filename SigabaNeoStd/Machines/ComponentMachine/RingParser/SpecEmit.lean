import SigabaNeoStd.Machines.ComponentMachine.RingParser.Spec

/-!
# The check pass decides equality with the emitted word

`okOf_emits_cellsOf`: started on the cell word of `w`, the check pass over a list of chunks accepts
exactly when the emitted word is `w`. The invariant (`EInv`): either a check failed and the emitted
prefix is no prefix of `w`, or no check failed, the emitted prefix `E` is a prefix of `w` and the
cursor is at cell `|E|`.
-/

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape

/-! ### Valid cells -/

theorem fr_nil : fr [] = [] := rfl

theorem fr_cons (b : Bool) (l : List Bool) : fr (b :: l) = true :: b :: fr l := rfl

theorem fr_append (a b : List Bool) : fr (a ++ b) = fr a ++ fr b := by
  simp [fr, List.flatMap_append]

@[simp] theorem length_fr (l : List Bool) : (fr l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [fr_cons]; simp [ih]; ring

theorem take_fr (n : ℕ) (l : List Bool) : (fr l).take (2 * n) = fr (l.take n) := by
  induction l generalizing n with
  | nil => simp [fr]
  | cons b l ih =>
    cases n with
    | zero => simp [fr]
    | succ n =>
      rw [fr_cons, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.take_succ_cons,
        List.take_succ_cons, ih, List.take_succ_cons, fr_cons]

theorem fr_inj {a b : List Bool} (h : fr a = fr b) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => simp [fr] at h
  | cons x a ih => cases b with
    | nil => simp [fr] at h
    | cons y b =>
      rw [fr_cons, fr_cons] at h
      simp only [List.cons.injEq, true_and] at h
      rw [h.1, ih h.2]

theorem getElem?_fr_even (u : List Bool) (i : ℕ) (hi : i < u.length) :
    (fr u)[2 * i]? = some true := by
  induction u generalizing i with
  | nil => simp at hi
  | cons b u ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [fr_cons, show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
      simp only [List.getElem?_cons_succ]
      exact ih i (by simp at hi; omega)

/-! ### The cursor -/

/-- The rest of the cell word after the valid cells. -/
def tailCells (junk : List Bool) : List Bool := junk.flatMap (fun b => [false, b]) ++ [false, false]

theorem cellsOf_eq (w junk : List Bool) : cellsOf w junk = fr w ++ tailCells junk := by
  simp [cellsOf, tailCells, List.append_assoc]

theorem tailCells_head (junk : List Bool) : ∃ T, tailCells junk = false :: T := by
  cases junk with
  | nil => exact ⟨[false], rfl⟩
  | cons b l => exact ⟨b :: (tailCells l), by simp [tailCells]⟩

theorem rotL_cells (E w' junk : List Bool) :
    rotL (2 * E.length) (cellsOf (E ++ w') junk) = fr w' ++ tailCells junk ++ fr E := by
  rw [rotL, cellsOf_eq, fr_append, List.rotate_eq_drop_append_take (by simp)]
  rw [List.append_assoc, List.drop_append_of_le_length (by simp),
    List.take_append_of_le_length (by simp)]
  have h : 2 * E.length = (fr E).length := by simp
  rw [h, List.drop_length, List.take_length]
  simp

/-! ### The invariant -/

/-- The invariant of the check pass after emitting the prefix `E`. -/
def EInv (w junk E : List Bool) (s : ES) : Prop :=
  (s.bad = true ∧ ¬ E <+: w) ∨
    (s.bad = false ∧ E <+: w ∧ s.c = rotL (2 * E.length) (cellsOf w junk))

theorem take_ne_of_not_prefix (E u w' junk : List Bool) (h : ¬ u <+: w') :
    (fr w' ++ tailCells junk ++ fr E).take (2 * u.length) ≠ fr u := by
  intro he
  by_cases hl : u.length ≤ w'.length
  · rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), take_fr] at he
    exact h (fr_inj he ▸ List.take_prefix _ _)
  · have h1 : ((fr w' ++ tailCells junk ++ fr E).take (2 * u.length))[2 * w'.length]? =
        (fr u)[2 * w'.length]? := by rw [he]
    rw [List.getElem?_take_of_lt (by omega), getElem?_fr_even u _ (by omega)] at h1
    obtain ⟨T, hT⟩ := tailCells_head junk
    rw [List.append_assoc, List.getElem?_append_right (by simp), hT] at h1
    simp at h1

theorem EInv_emit (w junk E : List Bool) (s : ES) (g : Bool) (u : List Bool)
    (h : EInv w junk E s) : EInv w junk (if g then E ++ u else E) (emit g u s) := by
  rcases h with ⟨hb, hp⟩ | ⟨hb, hp, hc⟩
  · left
    refine ⟨by simp [emit, hb], fun h' => hp ?_⟩
    split at h'
    · exact (List.prefix_append E u).trans h'
    · exact h'
  · cases g with
    | false =>
      right
      exact ⟨by simp [emit, hb], hp, by simp [emit, hc]⟩
    | true =>
      obtain ⟨w', rfl⟩ := hp
      rw [rotL_cells] at hc
      by_cases hu : u <+: w'
      · obtain ⟨w'', rfl⟩ := hu
        right
        have ht : (fr (u ++ w'') ++ (tailCells junk ++ fr E)).take (2 * u.length) = fr u := by
          rw [fr_append, List.append_assoc,
            List.take_append_of_le_length (by simp), show 2 * u.length = (fr u).length by simp]
          simp
        refine ⟨?_, ?_, ?_⟩
        · simp [emit, hb, hc, ht]
        · simp
        · simp only [emit, ite_true, hc, rotL, ← rotL_cells E (u ++ w'') junk, List.rotate_rotate]
          congr 1
          simp; ring
      · left
        refine ⟨?_, ?_⟩
        · simp only [emit, hb, hc, Bool.false_or, Bool.true_and, decide_eq_true_eq]
          exact take_ne_of_not_prefix E u w' junk hu
        · simp only [ite_true]
          intro h'
          exact hu ((List.prefix_append_right_inj E).mp h')

theorem okOf_of_EInv (w junk E : List Bool) (s : ES) (h : EInv w junk E s) :
    okOf s = decide (E = w) := by
  rcases h with ⟨hb, hp⟩ | ⟨hb, hp, hc⟩
  · simp only [okOf, hb, Bool.not_true, Bool.false_and]
    symm
    simp only [decide_eq_false_iff_not]
    rintro rfl
    exact hp (List.prefix_refl _)
  · obtain ⟨w', rfl⟩ := hp
    rw [rotL_cells] at hc
    simp only [okOf, hb, hc, Bool.not_false, Bool.true_and]
    cases w' with
    | nil =>
      obtain ⟨T, hT⟩ := tailCells_head junk
      simp [hT, hd, fr]
    | cons b w' => simp [hd, fr]

theorem emitted_cons (gu : Bool × List Bool) (l : List (Bool × List Bool)) :
    emitted (gu :: l) = (if gu.1 then gu.2 else []) ++ emitted l := by
  unfold emitted
  rcases gu with ⟨g, u⟩
  cases g <;> simp

theorem okOf_emits_of_EInv (w junk : List Bool) (l : List (Bool × List Bool)) :
    ∀ (E : List Bool) (s : ES), EInv w junk E s →
      okOf (emits l s) = decide (E ++ emitted l = w) := by
  induction l with
  | nil => intro E s h; simpa [emits, emitted] using okOf_of_EInv w junk E s h
  | cons gu l ih =>
    intro E s h
    have h' := ih _ _ (EInv_emit w junk E s gu.1 gu.2 h)
    simp only [emits, List.foldl_cons] at h' ⊢
    rw [h', emitted_cons]
    split <;> simp [List.append_assoc]

/-- **The check pass accepts exactly the emitted word.** -/
theorem okOf_emits_cellsOf (l : List (Bool × List Bool)) (w junk : List Bool) :
    okOf (emits l ⟨false, cellsOf w junk⟩) = decide (emitted l = w) := by
  have h := okOf_emits_of_EInv w junk l [] ⟨false, cellsOf w junk⟩
    (Or.inr ⟨rfl, List.nil_prefix, by simp [rotL]⟩)
  simpa using h

end SigabaNeo.ComponentMachines.RingParser
