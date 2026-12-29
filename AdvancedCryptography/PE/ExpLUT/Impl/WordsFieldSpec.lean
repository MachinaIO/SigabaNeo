import PE.ExpLUT.Component

/-!
# A streaming decoder for `Field`

`parseTuple` reads a bit string as a tuple of framed words. Here it is computed by a bit-serial
automaton: the state records whether the next bit is a data bit (`d`), whether a word is open
(`o`), the closed words and the word being read. The tuple is well formed exactly when the
automaton ends with no open word (`parseTuple_eq`). `Ps` keeps only the number of closed words and
the bits of word `j` (`field?_eq`), the state the machine of `Field` keeps.
-/

namespace AdvancedCryptography.ExpLUT.Arch

namespace FieldSpec

/-- The state with every word. -/
structure As where
  d : Bool
  o : Bool
  ws : List (List Bool)
  cur : List Bool

/-- One bit. -/
def astep (a : As) (b : Bool) : As :=
  if a.d then { a with d := false, cur := a.cur ++ [b] }
  else if b then { a with d := true, o := true }
  else { a with o := false, ws := a.ws ++ [a.cur], cur := [] }

theorem afold_unframe (ws : List (List Bool)) : ∀ (w : List Bool) (o : Bool) (cur u r : List Bool),
    unframe? w = some (u, r) →
    w.foldl astep ⟨false, o, ws, cur⟩ = r.foldl astep ⟨false, false, ws ++ [cur ++ u], []⟩
  | [], _, _, _, _, h => by simp [unframe?] at h
  | [true], _, _, _, _, h => by simp [unframe?] at h
  | true :: b :: rest, o, cur, u, r, h => by
    simp only [unframe?, Option.map_eq_some_iff] at h
    obtain ⟨⟨u', r'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp only [List.foldl_cons, astep, Bool.false_eq_true, ↓reduceIte]
    rw [afold_unframe ws rest true (cur ++ [b]) u' r' h1]
    simp
  | false :: rest, o, cur, u, r, h => by
    simp only [unframe?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [astep]

theorem afold_unframe_none (ws : List (List Bool)) : ∀ (w : List Bool) (o : Bool) (cur : List Bool),
    w ≠ [] → unframe? w = none →
    ((w.foldl astep ⟨false, o, ws, cur⟩).d || (w.foldl astep ⟨false, o, ws, cur⟩).o) = true
  | [], _, _, h, _ => absurd rfl h
  | [true], _, _, _, _ => by simp [astep]
  | true :: b :: rest, o, cur, _, h => by
    simp only [unframe?, Option.map_eq_none_iff] at h
    simp only [List.foldl_cons, astep, Bool.false_eq_true, ↓reduceIte]
    rcases rest with _ | ⟨c, rest⟩
    · simp
    · exact afold_unframe_none ws (c :: rest) true (cur ++ [b]) (by simp) h
  | false :: rest, _, _, _, h => by simp [unframe?] at h

theorem length_lt_of_unframe : ∀ (w u r : List Bool), unframe? w = some (u, r) → r.length < w.length
  | [], _, _, h => by simp [unframe?] at h
  | [true], _, _, h => by simp [unframe?] at h
  | true :: b :: rest, u, r, h => by
    simp only [unframe?, Option.map_eq_some_iff] at h
    obtain ⟨⟨u', r'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have := length_lt_of_unframe rest u' r' h1
    simp; omega
  | false :: rest, u, r, h => by
    simp only [unframe?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp

/-- **The automaton parses tuples.** -/
theorem parseTupleF_eq : ∀ (fuel : ℕ) (ws : List (List Bool)) (w : List Bool), w.length ≤ fuel →
    (parseTupleF fuel w).map (ws ++ ·) =
      (let a := w.foldl astep ⟨false, false, ws, []⟩
       if (a.d || a.o) = false then some a.ws else none)
  | _, ws, [], _ => by simp [parseTupleF]
  | 0, _, _ :: _, h => by simp at h
  | fuel + 1, ws, w@(x :: xs), h => by
    simp only [parseTupleF]
    rcases hu : unframe? (x :: xs) with _ | ⟨u, r⟩
    · have := afold_unframe_none ws (x :: xs) false [] (by simp) hu
      simp only [Option.map_none]
      split_ifs with hc
      · rw [hc] at this; exact absurd this (by simp)
      · rfl
    · have hl := length_lt_of_unframe _ _ _ hu
      have ih := parseTupleF_eq fuel (ws ++ [u]) r (by simp at h hl; omega)
      rw [afold_unframe ws (x :: xs) false [] u r hu]
      simp only [List.nil_append] at ih ⊢
      rw [← ih]
      cases parseTupleF fuel r <;> simp

theorem parseTuple_eq (w : List Bool) :
    parseTuple w =
      (let a := w.foldl astep ⟨false, false, [], []⟩
       if (a.d || a.o) = false then some a.ws else none) := by
  have := parseTupleF_eq w.length [] w le_rfl
  simpa [parseTuple] using this

/-- The state with the number of closed words and the bits of word `j`. -/
structure Ps where
  d : Bool
  o : Bool
  t : ℕ
  f : List Bool

/-- One bit. -/
def pstep (j : ℕ) (p : Ps) (b : Bool) : Ps :=
  if p.d then { p with d := false, f := if p.t = j then p.f ++ [b] else p.f }
  else if b then { p with d := true, o := true }
  else { p with o := false, t := p.t + 1 }

/-- The relation of the two states. -/
def Rel (j : ℕ) (a : As) (p : Ps) : Prop :=
  p.d = a.d ∧ p.o = a.o ∧ p.t = a.ws.length ∧
    p.f = if a.ws.length = j then a.cur else a.ws.getD j []

theorem rel_step (j : ℕ) {a : As} {p : Ps} (h : Rel j a p) (b : Bool) :
    Rel j (astep a b) (pstep j p b) := by
  obtain ⟨hd, ho, ht, hf⟩ := h
  unfold astep pstep
  rw [hd]
  by_cases had : a.d
  · simp only [had, ↓reduceIte]
    refine ⟨rfl, ho, ht, ?_⟩
    rw [ht]
    by_cases hj : a.ws.length = j <;> simp [hj, hf]
  · simp only [had, Bool.false_eq_true, ↓reduceIte]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, rfl, by simp [ht], ?_⟩
      simp only [List.length_append, List.length_singleton]
      by_cases hj : a.ws.length = j
      · subst hj; simp [hf, List.getD_eq_getElem?_getD]
      · by_cases hj' : a.ws.length + 1 = j
        · simp only [hj, ↓reduceIte] at hf
          simp only [hj', ↓reduceIte, hf]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : a.ws.length ≤ j)]
        · simp only [hj, ↓reduceIte] at hf
          simp only [hj', ↓reduceIte, hf, List.getD_eq_getElem?_getD]
          by_cases hlt : j < a.ws.length
          · rw [List.getElem?_append_left hlt]
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · simp only [↓reduceIte]
      exact ⟨rfl, rfl, ht, hf⟩

theorem rel_fold (j : ℕ) : ∀ (w : List Bool) (a : As) (p : Ps), Rel j a p →
    Rel j (w.foldl astep a) (w.foldl (pstep j) p)
  | [], _, _, h => h
  | b :: w, _, _, h => rel_fold j w _ _ (rel_step j h b)

/-- The length condition of `field?`. -/
def lenOk (M x : ℕ) (f : List Bool) : Bool :=
  if x = 1 then decide (f.length = M) else decide (f.length ≤ M)

/-- **`field?` from the small state.** -/
theorem field?_eq (n j M x : ℕ) (w : List Bool) :
    field? n j M x w =
      (let p := w.foldl (pstep j) ⟨false, false, 0, []⟩
       if (!p.d && !p.o && decide (p.t = n) && decide (j < n) && lenOk M x p.f) = true
       then some p.f else none) := by
  have hr := rel_fold j w ⟨false, false, [], []⟩ ⟨false, false, 0, []⟩
    ⟨rfl, rfl, rfl, by cases j <;> simp⟩
  obtain ⟨hd, ho, ht, hf⟩ := hr
  simp only [field?, parseTuple_eq]
  generalize w.foldl astep ⟨false, false, [], []⟩ = a at hd ho ht hf
  generalize w.foldl (pstep j) ⟨false, false, 0, []⟩ = p at hd ho ht hf
  rw [hd, ho, ht]
  by_cases hdo : (a.d || a.o) = false
  · simp only [hdo, ↓reduceIte]
    simp only [Bool.or_eq_false_iff] at hdo
    simp only [hdo.1, hdo.2, Bool.not_false, Bool.true_and]
    by_cases hn : a.ws.length = n
    · by_cases hjn : j < n
      · have hf' : p.f = a.ws.getD j [] := by rw [hf]; simp only [show ¬ a.ws.length = j by omega, ↓reduceIte]
        simp only [hn, hjn, decide_true, Bool.true_and, true_and, hf', lenOk]
        split_ifs <;> simp_all; omega
      · simp [hn, hjn]
    · simp [hn]
  · have : (a.d || a.o) = true := by cases h : (a.d || a.o) <;> simp_all
    simp only [hdo]
    rcases Bool.or_eq_true_iff.mp this with h | h <;> simp [h]

end FieldSpec

end AdvancedCryptography.ExpLUT.Arch
