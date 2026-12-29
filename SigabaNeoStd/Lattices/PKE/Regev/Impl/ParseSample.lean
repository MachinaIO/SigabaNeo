import SigabaNeoStd.Lattices.PKE.Regev.Impl.Shapes
import SigabaNeoStd.Circuit.Ops.KeyEq
import SigabaNeoStd.Lattices.PKE.Regev.Impl.MatBlocks

/-!
# `ParseSample` on column primitives

`ParseSample⟨m, n, K, N, W⟩` decodes the LWE pair framed in the first `l` of `N` bits. The
machine makes one pass over the `N` bits per output element (`m n` entries of `A`, then `m`
entries of `b`), whatever the bits are. A pass runs a streaming decoder of the three framing
levels (the outer frame, the rows inside it and the entries inside a row; after the outer frame,
the entries of `b`) on one-bit flags, keeps the position of the decoder against the target element
in binary countdown registers, and accumulates the target entry, least significant bit first,
modulo `2^K`. The accumulated `K` bits are then rotated into a preallocated output word.

The first section proves the streaming decoder (`DS`, `lv1`) equal to `parseSample`.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace ParseSampleTM

/-! ### The streaming decoder -/

/-- The bits after the first `i` framed words. -/
def skipW : ℕ → List Bool → List Bool
  | 0, s => s
  | i + 1, s => skipW i (unframeW s).2

/-- The framed word number `i` of a bit string. -/
def wordAt (i : ℕ) (s : List Bool) : List Bool := (unframeW (skipW i s)).1

theorem unframeW_tt (b : Bool) (r : List Bool) :
    unframeW (true :: b :: r) = (b :: (unframeW r).1, (unframeW r).2) := rfl
theorem unframeW_f (r : List Bool) : unframeW (false :: r) = ([], r) := rfl
theorem unframeW_t : unframeW [true] = ([], []) := rfl
theorem unframeW_nil : unframeW [] = ([], []) := rfl

theorem skipW_nil : ∀ i, skipW i [] = []
  | 0 => rfl
  | i + 1 => skipW_nil i

theorem skipW_succ_tt (i : ℕ) (b : Bool) (r : List Bool) :
    skipW (i + 1) (true :: b :: r) = skipW (i + 1) r := rfl
theorem skipW_succ_f (i : ℕ) (r : List Bool) : skipW (i + 1) (false :: r) = skipW i r := rfl
theorem skipW_succ_t (i : ℕ) : skipW (i + 1) [true] = [] := skipW_nil i

theorem wordAt_nil (i : ℕ) : wordAt i [] = [] := by simp [wordAt, skipW_nil, unframeW_nil]
theorem wordAt_t (i : ℕ) : wordAt i [true] = [] := by
  cases i
  · rfl
  · simp [wordAt, skipW_succ_t, unframeW_nil]
theorem wordAt_zero_tt (b : Bool) (r : List Bool) :
    wordAt 0 (true :: b :: r) = b :: wordAt 0 r := rfl
theorem wordAt_zero_f (r : List Bool) : wordAt 0 (false :: r) = [] := rfl
theorem wordAt_succ_tt (i : ℕ) (b : Bool) (r : List Bool) :
    wordAt (i + 1) (true :: b :: r) = wordAt (i + 1) r := rfl
theorem wordAt_succ_f (i : ℕ) (r : List Bool) : wordAt (i + 1) (false :: r) = wordAt i r := rfl

theorem unframeN_getD : ∀ (m i : ℕ) (s : List Bool), i < m → (unframeN m s).getD i [] = wordAt i s
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, 0, s, _ => rfl
  | m + 1, i + 1, s, h => by
    rw [unframeN, List.getD_cons_succ, unframeN_getD m i _ (by omega)]
    rfl

theorem length_unframeN : ∀ (m : ℕ) (s : List Bool), (unframeN m s).length = m
  | 0, _ => rfl
  | m + 1, s => by simp [unframeN, length_unframeN m]

/-- The state of the streaming decoder: the phase and word counters of each framing level and the
bits of the target entry seen so far. -/
structure DS where
  d1 : Bool
  done1 : Bool
  d2 : Bool
  c2 : ℕ
  d3 : Bool
  c3 : ℕ
  dB : Bool
  cB : ℕ
  E : List Bool

section Decoder

variable (eA eB : Bool) (ti tj : ℕ)

/-- A bit of the current row: the entries inside a row. -/
def lv3 (s : DS) (b : Bool) : DS :=
  if s.d3 then
    { s with d3 := false, E := (if eA && s.c2 == ti && s.c3 == tj then s.E ++ [b] else s.E) }
  else if b then { s with d3 := true } else { s with c3 := s.c3 + 1 }

/-- A bit inside the outer frame: the rows. -/
def lv2 (s : DS) (b : Bool) : DS :=
  if s.d2 then { (lv3 eA ti tj s b) with d2 := false }
  else if b then { s with d2 := true } else { s with c2 := s.c2 + 1, d3 := false, c3 := 0 }

/-- A bit after the outer frame: the entries of `b`. -/
def lvB (s : DS) (b : Bool) : DS :=
  if s.dB then { s with dB := false, E := (if eB && s.cB == ti then s.E ++ [b] else s.E) }
  else if b then { s with dB := true } else { s with cB := s.cB + 1 }

/-- One bit of the input. -/
def lv1 (s : DS) (b : Bool) : DS :=
  if s.done1 then lvB eB ti s b
  else if s.d1 then { (lv2 eA ti tj s b) with d1 := false }
  else if b then { s with d1 := true } else { s with done1 := true }

/-! #### Fields each level leaves alone -/

theorem lv3_d2 (s : DS) (b : Bool) : (lv3 eA ti tj s b).d2 = s.d2 := by
  unfold lv3; split_ifs <;> rfl
theorem lv3_c2 (s : DS) (b : Bool) : (lv3 eA ti tj s b).c2 = s.c2 := by
  unfold lv3; split_ifs <;> rfl
theorem lv3_d1 (s : DS) (b : Bool) : (lv3 eA ti tj s b).d1 = s.d1 := by
  unfold lv3; split_ifs <;> rfl
theorem lv3_done1 (s : DS) (b : Bool) : (lv3 eA ti tj s b).done1 = s.done1 := by
  unfold lv3; split_ifs <;> rfl
theorem lv3_dB (s : DS) (b : Bool) : (lv3 eA ti tj s b).dB = s.dB := by
  unfold lv3; split_ifs <;> rfl
theorem lv3_cB (s : DS) (b : Bool) : (lv3 eA ti tj s b).cB = s.cB := by
  unfold lv3; split_ifs <;> rfl

theorem lv3_set_d2 (s : DS) (b x : Bool) :
    lv3 eA ti tj { s with d2 := x } b = { (lv3 eA ti tj s b) with d2 := x } := by
  unfold lv3; split_ifs <;> rfl

theorem lv2_d1 (s : DS) (b : Bool) : (lv2 eA ti tj s b).d1 = s.d1 := by
  unfold lv2; split_ifs <;> simp [lv3_d1]
theorem lv2_done1 (s : DS) (b : Bool) : (lv2 eA ti tj s b).done1 = s.done1 := by
  unfold lv2; split_ifs <;> simp [lv3_done1]
theorem lv2_dB (s : DS) (b : Bool) : (lv2 eA ti tj s b).dB = s.dB := by
  unfold lv2; split_ifs <;> simp [lv3_dB]
theorem lv2_cB (s : DS) (b : Bool) : (lv2 eA ti tj s b).cB = s.cB := by
  unfold lv2; split_ifs <;> simp [lv3_cB]

theorem lv2_set_d1 (s : DS) (b x : Bool) :
    lv2 eA ti tj { s with d1 := x } b = { (lv2 eA ti tj s b) with d1 := x } := by
  unfold lv2 lv3; split_ifs <;> rfl

theorem lvB_set_done1 (s : DS) (b x : Bool) :
    lvB eB ti { s with done1 := x } b = { (lvB eB ti s b) with done1 := x } := by
  unfold lvB; split_ifs <;> rfl

theorem lvB_done1 (s : DS) (b : Bool) : (lvB eB ti s b).done1 = s.done1 := by
  unfold lvB; split_ifs <;> rfl

theorem foldl_field {f : DS → Bool → DS} {α : Type} (g : DS → α) (hf : ∀ s b, g (f s b) = g s) :
    ∀ (u : List Bool) (s : DS), g (u.foldl f s) = g s
  | [], _ => rfl
  | b :: u, s => by rw [List.foldl_cons, foldl_field g hf u, hf]

theorem lv2_lv2_true (s : DS) (b : Bool) (h : s.d2 = false) :
    lv2 eA ti tj (lv2 eA ti tj s true) b = lv3 eA ti tj s b := by
  obtain ⟨d1, done1, d2, c2, d3, c3, dB, cB, E⟩ := s
  simp only at h
  subst h
  cases b <;> cases d3 <;> simp [lv2, lv3]

/-! #### The entries inside a row -/

theorem fold_lv3 : ∀ (u : List Bool) (s : DS), s.d3 = false →
    (u.foldl (lv3 eA ti tj) s).E = s.E ++
      (if eA && s.c2 == ti && decide (s.c3 ≤ tj) then wordAt (tj - s.c3) u else [])
  | [], s, _ => by simp [wordAt_nil]
  | [true], s, h => by simp [lv3, h, wordAt_t]
  | false :: u, s, h => by
    rw [List.foldl_cons, fold_lv3 u _ (by simp [lv3, h])]
    simp only [lv3, h, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : s.c3 = tj
    · subst hc; simp [wordAt_zero_f]
    · by_cases hc' : s.c3 < tj
      · obtain ⟨d, hd⟩ : ∃ d, tj - s.c3 = d + 1 := ⟨tj - s.c3 - 1, by omega⟩
        have e : tj - (s.c3 + 1) = d := by omega
        simp [hd, e, wordAt_succ_f, show s.c3 ≤ tj by omega, show s.c3 + 1 ≤ tj by omega]
      · simp [show ¬ s.c3 ≤ tj by omega, show ¬ s.c3 + 1 ≤ tj by omega]
  | true :: b :: u, s, h => by
    rw [List.foldl_cons, List.foldl_cons, fold_lv3 u _ (by simp [lv3, h])]
    simp only [lv3, h, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
    by_cases hc : s.c3 = tj
    · subst hc
      by_cases he : (eA && s.c2 == ti) = true
      · simp [he, wordAt_zero_tt]
      · simp [he]
    · by_cases hc' : s.c3 < tj
      · obtain ⟨d, hd⟩ : ∃ d, tj - s.c3 = d + 1 := ⟨tj - s.c3 - 1, by omega⟩
        simp [hd, wordAt_succ_tt, hc, Ne.symm hc]
      · simp [show ¬ s.c3 ≤ tj by omega, hc]

/-! #### The entries of `b` -/

theorem fold_lvB : ∀ (u : List Bool) (s : DS), s.dB = false →
    (u.foldl (lvB eB ti) s).E = s.E ++
      (if eB && decide (s.cB ≤ ti) then wordAt (ti - s.cB) u else [])
  | [], s, _ => by simp [wordAt_nil]
  | [true], s, h => by simp [lvB, h, wordAt_t]
  | false :: u, s, h => by
    rw [List.foldl_cons, fold_lvB u _ (by simp [lvB, h])]
    simp only [lvB, h, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : s.cB = ti
    · subst hc; simp [wordAt_zero_f]
    · by_cases hc' : s.cB < ti
      · obtain ⟨d, hd⟩ : ∃ d, ti - s.cB = d + 1 := ⟨ti - s.cB - 1, by omega⟩
        have e : ti - (s.cB + 1) = d := by omega
        simp [hd, e, wordAt_succ_f, show s.cB ≤ ti by omega, show s.cB + 1 ≤ ti by omega]
      · simp [show ¬ s.cB ≤ ti by omega, show ¬ s.cB + 1 ≤ ti by omega]
  | true :: b :: u, s, h => by
    rw [List.foldl_cons, List.foldl_cons, fold_lvB u _ (by simp [lvB, h])]
    simp only [lvB, h, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
    by_cases hc : s.cB = ti
    · subst hc
      cases eB <;> simp [wordAt_zero_tt]
    · by_cases hc' : s.cB < ti
      · obtain ⟨d, hd⟩ : ∃ d, ti - s.cB = d + 1 := ⟨ti - s.cB - 1, by omega⟩
        simp [hd, wordAt_succ_tt, hc]
      · simp [show ¬ s.cB ≤ ti by omega, hc]

/-! #### The rows -/

/-- The target row, seen from a state of the row level: `u` read of the current row `c`, then the
rest `r` of the outer word. -/
def rowOf (c : ℕ) (u r : List Bool) : List Bool :=
  if c = ti then u ++ wordAt 0 r else wordAt (ti - c) r

theorem fold_lv2 : ∀ (r u : List Bool) (s : DS), s.d2 = false → s.d3 = false → s.c3 = 0 →
    ((r.foldl (lv2 eA ti tj) (u.foldl (lv3 eA ti tj) s))).E = s.E ++
      (if eA && decide (s.c2 ≤ ti) then wordAt tj (rowOf ti s.c2 u r) else [])
  | [], u, s, h2, h3, hc => by
    rw [List.foldl_nil, fold_lv3 eA ti tj u s h3, hc]
    by_cases hc2 : s.c2 = ti
    · simp [rowOf, hc2, wordAt_nil]
    · cases eA <;> simp [rowOf, hc2, wordAt_nil]
  | [true], u, s, h2, h3, hc => by
    have hd2 : (u.foldl (lv3 eA ti tj) s).d2 = false := by
      rw [foldl_field DS.d2 (lv3_d2 eA ti tj)]; exact h2
    rw [List.foldl_cons, List.foldl_nil]
    simp only [lv2, hd2, Bool.false_eq_true, ↓reduceIte]
    rw [fold_lv3 eA ti tj u s h3, hc]
    by_cases hc2 : s.c2 = ti
    · simp [rowOf, hc2, wordAt_t]
    · cases eA <;> simp [rowOf, hc2, wordAt_t, wordAt_nil]
  | false :: r, u, s, h2, h3, hc => by
    have hd2 : (u.foldl (lv3 eA ti tj) s).d2 = false := by
      rw [foldl_field DS.d2 (lv3_d2 eA ti tj)]; exact h2
    have hc2' : (u.foldl (lv3 eA ti tj) s).c2 = s.c2 := foldl_field DS.c2 (lv3_c2 eA ti tj) u s
    rw [List.foldl_cons]
    have := fold_lv2 r [] (lv2 eA ti tj (u.foldl (lv3 eA ti tj) s) false)
      (by simp [lv2, hd2]) (by simp [lv2, hd2]) (by simp [lv2, hd2])
    rw [List.foldl_nil] at this
    have e2 : (lv2 eA ti tj (u.foldl (lv3 eA ti tj) s) false).c2 = s.c2 + 1 := by
      simp [lv2, hd2, hc2']
    have eE : (lv2 eA ti tj (u.foldl (lv3 eA ti tj) s) false).E = (u.foldl (lv3 eA ti tj) s).E := by
      simp [lv2, hd2]
    rw [e2, eE] at this
    rw [this, fold_lv3 eA ti tj u s h3, hc]
    by_cases hc2 : s.c2 = ti
    · subst hc2; cases eA <;> simp [rowOf, wordAt_zero_f]
    · by_cases hlt : s.c2 < ti
      · obtain ⟨d, hd⟩ : ∃ d, ti - s.c2 = d + 1 := ⟨ti - s.c2 - 1, by omega⟩
        have e : ti - (s.c2 + 1) = d := by omega
        by_cases hd0 : s.c2 + 1 = ti
        · have : d = 0 := by omega
          subst this
          cases eA <;> simp [rowOf, hc2, hd0, hd, wordAt_succ_f, show s.c2 ≤ ti by omega]
        · cases eA <;> simp [rowOf, hc2, hd0, hd, e, wordAt_succ_f, show s.c2 ≤ ti by omega,
            show s.c2 + 1 ≤ ti by omega]
      · cases eA <;> simp [rowOf, hc2, show ¬ s.c2 ≤ ti by omega, show ¬ s.c2 + 1 ≤ ti by omega]
  | true :: b :: r, u, s, h2, h3, hc => by
    have hd2 : (u.foldl (lv3 eA ti tj) s).d2 = false := by
      rw [foldl_field DS.d2 (lv3_d2 eA ti tj)]; exact h2
    rw [List.foldl_cons, List.foldl_cons]
    have e : lv2 eA ti tj (lv2 eA ti tj (u.foldl (lv3 eA ti tj) s) true) b =
        (u ++ [b]).foldl (lv3 eA ti tj) s := by
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact lv2_lv2_true eA ti tj _ _ hd2
    rw [e, fold_lv2 r (u ++ [b]) s h2 h3 hc]
    by_cases hc2 : s.c2 = ti
    · simp [rowOf, hc2, wordAt_zero_tt]
    · by_cases hlt : s.c2 < ti
      · obtain ⟨d, hd⟩ : ∃ d, ti - s.c2 = d + 1 := ⟨ti - s.c2 - 1, by omega⟩
        simp [rowOf, hc2, hd, wordAt_succ_tt]
      · simp [rowOf, hc2, show ¬ s.c2 ≤ ti by omega]

/-! #### The outer frame -/

theorem fold_lvB_done1 : ∀ (u : List Bool) (s : DS) (x : Bool),
    u.foldl (lvB eB ti) { s with done1 := x } = { (u.foldl (lvB eB ti) s) with done1 := x }
  | [], _, _ => rfl
  | b :: u, s, x => by rw [List.foldl_cons, List.foldl_cons, lvB_set_done1, fold_lvB_done1 u]

theorem fold_lv1_done : ∀ (u : List Bool) (s : DS), s.done1 = true →
    u.foldl (lv1 eA eB ti tj) s = u.foldl (lvB eB ti) s
  | [], _, _ => rfl
  | b :: u, s, h => by
    rw [List.foldl_cons, List.foldl_cons]
    have e : lv1 eA eB ti tj s b = lvB eB ti s b := by simp [lv1, h]
    rw [e, fold_lv1_done u _ (by rw [lvB_done1]; exact h)]

theorem fold_lv1 : ∀ (w : List Bool) (s : DS), s.d1 = false → s.done1 = false →
    (w.foldl (lv1 eA eB ti tj) s).E =
      ((unframeW w).2.foldl (lvB eB ti) ((unframeW w).1.foldl (lv2 eA ti tj) s)).E
  | [], _, _, _ => rfl
  | [true], s, h1, h2 => by simp [lv1, h1, h2, unframeW_t]
  | false :: r, s, h1, h2 => by
    rw [List.foldl_cons, unframeW_f]
    have e : lv1 eA eB ti tj s false = { s with done1 := true } := by simp [lv1, h1, h2]
    rw [e, fold_lv1_done eA eB ti tj r _ rfl, fold_lvB_done1]
    rfl
  | true :: b :: r, s, h1, h2 => by
    rw [List.foldl_cons, List.foldl_cons, unframeW_tt]
    have e : lv1 eA eB ti tj (lv1 eA eB ti tj s true) b = lv2 eA ti tj s b := by
      obtain ⟨d1, done1, d2, c2, d3, c3, dB, cB, E⟩ := s
      simp only at h1 h2
      subst h1 h2
      cases b <;> cases d2 <;> cases d3 <;> simp [lv1, lv2, lv3]
    rw [e, fold_lv1 r _ (by rw [lv2_d1]; exact h1) (by rw [lv2_done1]; exact h2)]
    rfl

/-- The initial state. -/
def DS.init (E : List Bool) : DS := ⟨false, false, false, 0, false, 0, false, 0, E⟩

/-- **The streaming decoder reads the target entries.** -/
theorem decode (w E : List Bool) :
    (w.foldl (lv1 eA eB ti tj) (DS.init E)).E = E ++
      (if eA then wordAt tj (wordAt ti (unframeW w).1) else []) ++
      (if eB then wordAt ti (unframeW w).2 else []) := by
  rw [fold_lv1 eA eB ti tj w _ rfl rfl]
  have h2 := fold_lv2 eA ti tj (unframeW w).1 [] (DS.init E) rfl rfl rfl
  rw [List.foldl_nil] at h2
  set s1 := (unframeW w).1.foldl (lv2 eA ti tj) (DS.init E)
  have hdB : s1.dB = false := by
    rw [foldl_field DS.dB (lv2_dB eA ti tj)]; rfl
  have hcB : s1.cB = 0 := by
    rw [foldl_field DS.cB (lv2_cB eA ti tj)]; rfl
  rw [fold_lvB eB ti _ s1 hdB, h2, hcB]
  by_cases h0 : ti = 0
  · subst h0; cases eA <;> cases eB <;> simp [DS.init, rowOf]
  · cases eA <;> cases eB <;> simp [DS.init, rowOf, Ne.symm h0]

end Decoder

/-- The entries of `parseSample` as words of the decoder. -/
theorem parseSample_eq (m n K : ℕ) (w : List Bool) :
    parseSample m n K w =
      ((List.range (m * n)).map fun k =>
          ofBitsLE (wordAt (k % n) (wordAt (k / n) (unframeW w).1)) % 2 ^ K,
        (List.range m).map fun i => ofBitsLE (wordAt i (unframeW w).2) % 2 ^ K) := by
  simp only [parseSample, Prod.mk.injEq]
  constructor
  · refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hk'
      · exact h
    have h1 : k / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk')
    rw [unframeN_getD m _ _ h1, unframeN_getD n _ _ (Nat.mod_lt _ hn)]
  · refine List.ext_getElem (by simp [length_unframeN]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range]
    congr 2
    have := unframeN_getD m i (unframeW w).2 (by simpa [length_unframeN] using h₁)
    rw [List.getD_eq_getElem _ _ (by simpa [length_unframeN] using h₁)] at this
    exact this

/-! ### Loop-free programs on list stores -/

section LRun

variable {k : ℕ}

/-- A loop-free program on a store given as the list of its words (loops are skipped). -/
def lrun : Prog k → List (List Bool) → List (List Bool)
  | .prim p, l => KeyEqTM.lapply p l
  | .coin i, l => l.set i [false]
  | .seq p q, l => lrun q (lrun p l)
  | .ifBlank i p q, l => if l.getD i [] = [] then lrun p l else lrun q l
  | .ifBit i p q, l => if hd (l.getD i []) = true then lrun p l else lrun q l
  | .loop _ _, l => l

theorem length_lapply (p : Prim k) (l : List (List Bool)) : (KeyEqTM.lapply p l).length = l.length := by
  cases p <;> simp [KeyEqTM.lapply]

theorem length_lrun : ∀ (p : Prog k) (l : List (List Bool)), (lrun p l).length = l.length
  | .prim p, l => length_lapply p l
  | .coin i, l => by simp [lrun]
  | .seq p q, l => by rw [lrun, length_lrun q, length_lrun p]
  | .ifBlank i p q, l => by simp only [lrun]; split_ifs <;> simp [length_lrun]
  | .ifBit i p q, l => by simp only [lrun]; split_ifs <;> simp [length_lrun]
  | .loop _ _, l => rfl

theorem run_lrun : ∀ (p : Prog k), PortTM.loopFreeB p = true → ∀ (l : List (List Bool)), l.length = k →
    run p (ofList l) = ofList (lrun p l)
  | .prim p, _, l, hl => KeyEqTM.run_prim_ofList p l hl
  | .coin i, _, l, hl => by
    simp only [run, lrun]
    exact update_ofList l i [false] (by rw [hl]; exact i.isLt)
  | .seq p q, h, l, hl => by
    simp only [PortTM.loopFreeB, Bool.and_eq_true] at h
    rw [run_seq, run_lrun p h.1 l hl, run_lrun q h.2 _ (by rw [length_lrun, hl])]
    rfl
  | .ifBlank i p q, h, l, hl => by
    simp only [PortTM.loopFreeB, Bool.and_eq_true] at h
    rw [run_ifBlank, ofList_apply]
    simp only [lrun]
    split_ifs
    · exact run_lrun p h.1 l hl
    · exact run_lrun q h.2 l hl
  | .ifBit i p q, h, l, hl => by
    simp only [PortTM.loopFreeB, Bool.and_eq_true] at h
    rw [run_ifBit, ofList_apply]
    simp only [lrun]
    split_ifs
    · exact run_lrun p h.1 l hl
    · exact run_lrun q h.2 l hl
  | .loop _ _, h, _, _ => absurd h (by simp [PortTM.loopFreeB])

/-- `f` or `g` by a bit. -/
def selOp (b : Bool) (f g : DigitOp) : DigitOp := fun x y c => bif b then f x y c else g x y c

theorem carryOp_selOp (b : Bool) (f g : DigitOp) (xs ys : List Bool) :
    (carryOp (selOp b f g) xs ys).2 = if b then (carryOp f xs ys).2 else (carryOp g xs ys).2 := by
  cases b <;> rfl

/-- A balanced branch: `carry f i j` if the bit `c` is set, otherwise `carry g i j`. -/
def cif (c : Fin k) (f g : DigitOp) (i j : Fin k) : Prog k :=
  .ifBit c (.prim (.carry f i j)) (.prim (.carry g i j))

theorem lrun_cif (c : Fin k) (f g : DigitOp) (i j : Fin k) (l : List (List Bool)) :
    lrun (cif c f g i j) l = l.set i (if hd (l.getD c []) = true then
      (carryOp f (l.getD i []) (l.getD j [])).2 else (carryOp g (l.getD i []) (l.getD j [])).2) := by
  simp only [cif, lrun, KeyEqTM.lapply]
  split_ifs <;> rfl

theorem lrun_seq (p q : Prog k) (l : List (List Bool)) : lrun (.seq p q) l = lrun q (lrun p l) := rfl
theorem lrun_prim (p : Prim k) (l : List (List Bool)) : lrun (.prim p) l = KeyEqTM.lapply p l := rfl

end LRun

/-! ### The tapes -/

/-- The words of the `57` tapes. -/
structure Sto where
  m : List Bool
  n : List Bool
  K : List Bool
  N : List Bool
  W : List Bool
  x : List Bool
  l : List Bool
  D : List Bool
  C : List Bool
  remL : List Bool
  d1 : List Bool
  done1 : List Bool
  d2 : List Bool
  remI : List Bool
  passI : List Bool
  d3 : List Bool
  remJ : List Bool
  passJ : List Bool
  dB : List Bool
  remB : List Bool
  passB : List Bool
  acc : List Bool
  mkr : List Bool
  xb : List Bool
  a : List Bool
  b : List Bool
  c : List Bool
  e : List Bool
  f : List Bool
  g : List Bool
  h : List Bool
  ti : List Bool
  tj : List Bool
  outA : List Bool
  outB : List Bool
  zW : List Bool
  oneW : List Bool
  zM : List Bool
  oneM : List Bool
  zN : List Bool
  oneN : List Bool
  zK : List Bool
  mk0 : List Bool
  T1 : List Bool
  F1 : List Bool
  EA : List Bool
  EB : List Bool
  UK : List Bool
  Um : List Bool
  Un : List Bool
  TB : List Bool
  rem : List Bool
  C1 : List Bool
  C2 : List Bool
  CK : List Bool
  pI : List Bool
  pB : List Bool

def Sto.toL (s : Sto) : List (List Bool) :=
  [s.m, s.n, s.K, s.N, s.W, s.x, s.l, s.D, s.C, s.remL, s.d1, s.done1, s.d2, s.remI, s.passI,
   s.d3, s.remJ, s.passJ, s.dB, s.remB, s.passB, s.acc, s.mkr, s.xb, s.a, s.b, s.c, s.e, s.f, s.g,
   s.h, s.ti, s.tj, s.outA, s.outB, s.zW, s.oneW, s.zM, s.oneM, s.zN, s.oneN, s.zK, s.mk0, s.T1,
   s.F1, s.EA, s.EB, s.UK, s.Um, s.Un, s.TB, s.rem, s.C1, s.C2, s.CK, s.pI, s.pB]

theorem length_toL (s : Sto) : s.toL.length = 57 := rfl

/-- The digit operation `x ∧ y` on one-bit words. -/
def andOp : DigitOp := fun x y _ => (x && y, false)
/-- Shift left: each digit takes the next one, the last becomes `0`. -/
def shlOp : DigitOp := fun x _ c => (c, x)

local notation "cp" i:max j:max => Prog.prim (Prim.copy i j)
local notation "cr" f:max i:max j:max => Prog.prim (Prim.carry f i j)
local notation "cl" i:max => Prog.prim (Prim.clear i)

/-- One round of a pass: read the next bit and advance the decoder (tapes as in `Sto`). -/
def body : Prog 57 :=
  seqs (.prim (.pop 7 23))
  [ .prim (.eq 9 35 24), cr PortTM.norOp 24 24,
    cif 24 subBit keepOp 9 36,
    -- level 1, `24` the valid flag
    cp 25 24, cr PortTM.andNotOp 25 11,
    cr andOp 24 11,
    cp 26 25, cr andOp 26 10,
    cr PortTM.andNotOp 25 10,
    cr PortTM.andNotOp 10 26, cp 27 25, cr andOp 27 23, cr PortTM.orOp 10 27,
    cr PortTM.andNotOp 25 23, cr PortTM.orOp 11 25,
    -- level 2 on `26`
    cp 25 26, cr andOp 25 12,
    cr PortTM.andNotOp 26 12,
    cr PortTM.andNotOp 12 25,
    cp 27 26, cr andOp 27 23, cr PortTM.orOp 12 27,
    cr PortTM.andNotOp 26 23,
    .prim (.eq 13 37 27),
    cp 28 27, cr PortTM.andNotOp 28 14,
    cp 29 26, cr PortTM.andNotOp 29 27,
    cr andOp 27 26, cr PortTM.orOp 14 27,
    cif 29 subBit keepOp 13 38,
    -- level 3 on `25`
    cp 27 25, cr andOp 27 15,
    cr PortTM.andNotOp 25 15,
    cr PortTM.andNotOp 15 27,
    cp 29 25, cr andOp 29 23, cr PortTM.orOp 15 29,
    cr PortTM.andNotOp 15 26,
    cr PortTM.andNotOp 25 23,
    .prim (.eq 16 39 29),
    cp 30 29, cr PortTM.andNotOp 30 17,
    cr andOp 28 30,
    cp 30 25, cr PortTM.andNotOp 30 29,
    cr andOp 29 25, cr PortTM.orOp 17 29,
    cr PortTM.andNotOp 17 26,
    cif 30 subBit keepOp 16 40,
    cif 26 takeOp' keepOp 16 32,
    cr andOp 27 28,
    -- level B on `24`
    cp 25 24, cr andOp 25 18,
    cr PortTM.andNotOp 24 18,
    cr PortTM.andNotOp 18 25,
    cp 26 24, cr andOp 26 23, cr PortTM.orOp 18 26,
    cr PortTM.andNotOp 24 23,
    .prim (.eq 19 37 26),
    cp 28 26, cr PortTM.andNotOp 28 20,
    cp 29 24, cr PortTM.andNotOp 29 26,
    cr andOp 26 24, cr PortTM.orOp 20 26,
    cif 29 subBit keepOp 19 38,
    cr andOp 25 28, cr PortTM.orOp 27 25,
    -- the target entry
    cp 25 27, cr andOp 25 23,
    cif 25 addBit keepOp 21 22,
    cif 27 addBit keepOp 22 22,
    cl 23, cl 24, cl 25, cl 26, cl 27, cl 28, cl 29, cl 30 ]

theorem loopFree_body : PortTM.loopFreeB body = true := rfl

/-! ### Word arithmetic -/

theorem bitsBE_add (w a b : ℕ) :
    (carryOp addBit (Component.bitsBE w a) (Component.bitsBE w b)).2 = Component.bitsBE w ((a + b) % 2 ^ w) := by
  have hl : (carryOp addBit (Component.bitsBE w a) (Component.bitsBE w b)).2.length = w := by simp
  rw [← bitsBE_bitsVal hl, bitsVal_add _ _ (by simp), bitsVal_bitsBE, bitsVal_bitsBE,
    Component.length_bitsBE, ← Nat.add_mod]

theorem bitsBE_sub_one (w u : ℕ) (hu : u < 2 ^ w) (h0 : u ≠ 0) :
    (carryOp subBit (Component.bitsBE w u) (Component.bitsBE w 1)).2 = Component.bitsBE w (u - 1) := by
  have hl : (carryOp subBit (Component.bitsBE w u) (Component.bitsBE w 1)).2.length = w := by simp
  rw [← bitsBE_bitsVal hl]
  congr 1
  have h := bitsVal_sub (Component.bitsBE w u) (Component.bitsBE w 1) (by simp)
  rw [bitsVal_bitsBE, bitsVal_bitsBE, Component.length_bitsBE, Nat.mod_eq_of_lt hu] at h
  have hw : 1 < 2 ^ w := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr h0) hu
  rw [Nat.mod_eq_of_lt hw] at h
  have hu' : (u : ℤ) < 2 ^ w := by exact_mod_cast hu
  have : ((u : ℤ) - 1) % 2 ^ w = (u - 1 : ℕ) := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  exact_mod_cast h.trans this

theorem bitsBE_eq_zero (w u : ℕ) (hu : u < 2 ^ w) :
    decide (Component.bitsBE w u = Component.bitsBE w 0) = decide (u = 0) := by
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg bitsVal h
  rwa [bitsVal_bitsBE, bitsVal_bitsBE, Nat.mod_eq_of_lt hu, Nat.zero_mod] at this

theorem carryOp_takeOp'_of_length {xs ys : List Bool} (h : ys.length = xs.length) :
    (carryOp takeOp' xs ys).2 = ys := by
  rw [ArithTM.carryOp_takeOp'_eq, ArithTM.ext_of_le (by omega), ← h, List.take_length]

theorem ofBitsLE_append (E : List Bool) (x : Bool) :
    ofBitsLE (E ++ [x]) = ofBitsLE E + x.toNat * 2 ^ E.length := by
  induction E with
  | nil => simp [ofBitsLE]
  | cons y E ih =>
    simp only [ofBitsLE, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, pow_succ]; ring

/-! ### One round -/

/-- The words of a pass: the frame `s0` with the decoder state `st` after `t` bits. -/
def enc (s0 : Sto) (W sm sn K lv ti tj : ℕ) (eA eB : Bool) (st : DS) (t : ℕ) : Sto :=
  { s0 with
    D := s0.x.drop t
    remL := Component.bitsBE W (lv - t)
    d1 := [st.d1]
    done1 := [st.done1]
    d2 := [st.d2]
    remI := Component.bitsBE sm (ti - st.c2)
    passI := [!eA || decide (ti < st.c2)]
    d3 := [st.d3]
    remJ := Component.bitsBE sn (tj - st.c3)
    passJ := [decide (tj < st.c3)]
    dB := [st.dB]
    remB := Component.bitsBE sm (ti - st.cB)
    passB := [!eB || decide (ti < st.cB)]
    acc := Component.bitsBE K (ofBitsLE st.E % 2 ^ K)
    mkr := Component.bitsBE K (2 ^ st.E.length % 2 ^ K)
    xb := []
    a := []
    b := []
    c := []
    e := []
    f := []
    g := []
    h := [] }

/-- The frame of a pass. -/
structure Frame (s0 : Sto) (W sm sn lv ti tj : ℕ) : Prop where
  fzW : s0.zW = Component.bitsBE W 0
  foneW : s0.oneW = Component.bitsBE W 1
  fzM : s0.zM = Component.bitsBE sm 0
  foneM : s0.oneM = Component.bitsBE sm 1
  fzN : s0.zN = Component.bitsBE sn 0
  foneN : s0.oneN = Component.bitsBE sn 1
  ftj : s0.tj = Component.bitsBE sn tj
  hlv : lv < 2 ^ W
  hti : ti < 2 ^ sm
  htj : tj < 2 ^ sn

set_option maxHeartbeats 4000000 in
theorem step (s0 : Sto) {W sm sn K lv ti tj : ℕ} (eA eB : Bool) (hf : Frame s0 W sm sn lv ti tj)
    (st : DS) (t : ℕ) (ht : t < s0.x.length) :
    lrun body (enc s0 W sm sn K lv ti tj eA eB st t).toL =
      (enc s0 W sm sn K lv ti tj eA eB
        (if t < lv then lv1 eA eB ti tj st (s0.x.getD t false) else st) (t + 1)).toL := by
  have hx : (List.take 1 (s0.x.drop t)).headD false = s0.x.getD t false := by
    have e : s0.x.drop t = s0.x[t] :: s0.x.drop (t + 1) := List.drop_eq_getElem_cons ht
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    rfl
  have hD : (s0.x.drop t).tail = s0.x.drop (t + 1) := by rw [List.tail_drop]
  have zl := bitsBE_eq_zero W (lv - t) (by have := hf.hlv; omega)
  have zI := bitsBE_eq_zero sm (ti - st.c2) (by have := hf.hti; omega)
  have zJ := bitsBE_eq_zero sn (tj - st.c3) (by have := hf.htj; omega)
  have zB := bitsBE_eq_zero sm (ti - st.cB) (by have := hf.hti; omega)
  simp only [body, seqs, lrun_seq, lrun_cif, lrun_prim, KeyEqTM.lapply, Sto.toL, enc, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
    List.set_cons_succ, List.set_cons_zero, PortTM.carryOp_one, List.headD_cons, hd_cons,
    PortTM.norOp, PortTM.andNotOp, andOp, PortTM.orOp, hx, hD, hf.fzW, hf.foneW, hf.fzM, hf.foneM,
    hf.fzN, hf.foneN, hf.ftj, zl, zI, zJ, zB, carryOp_keepOp]
  have hti := hf.hti
  have htj := hf.htj
  by_cases hv : t < lv
  · have h0 : decide (lv - t = 0) = false := by simp; omega
    simp only [hv, ↓reduceIte, h0]
    have hl : (carryOp subBit (Component.bitsBE W (lv - t)) (Component.bitsBE W 1)).2 = Component.bitsBE W (lv - (t + 1)) := by
      rw [bitsBE_sub_one _ _ (by have := hf.hlv; omega) (by omega), Nat.sub_sub]
    generalize s0.x.getD t false = xt
    obtain ⟨d1, done1, d2, c2, d3, c3, dB, cB, E⟩ := st
    have sI : ti - c2 ≠ 0 → (carryOp subBit (Component.bitsBE sm (ti - c2)) (Component.bitsBE sm 1)).2 =
        Component.bitsBE sm (ti - (c2 + 1)) := fun h => by
      rw [bitsBE_sub_one _ _ (by omega) h, Nat.sub_sub]
    have sJ : tj - c3 ≠ 0 → (carryOp subBit (Component.bitsBE sn (tj - c3)) (Component.bitsBE sn 1)).2 =
        Component.bitsBE sn (tj - (c3 + 1)) := fun h => by
      rw [bitsBE_sub_one _ _ (by omega) h, Nat.sub_sub]
    have sB : ti - cB ≠ 0 → (carryOp subBit (Component.bitsBE sm (ti - cB)) (Component.bitsBE sm 1)).2 =
        Component.bitsBE sm (ti - (cB + 1)) := fun h => by
      rw [bitsBE_sub_one _ _ (by omega) h, Nat.sub_sub]
    have tJ : (carryOp takeOp' (Component.bitsBE sn (tj - (c3 + 1))) (Component.bitsBE sn tj)).2 = Component.bitsBE sn tj :=
      carryOp_takeOp'_of_length (by simp)
    have tJ' : (carryOp takeOp' (Component.bitsBE sn (tj - c3)) (Component.bitsBE sn tj)).2 = Component.bitsBE sn tj :=
      carryOp_takeOp'_of_length (by simp)
    simp only [hl, bitsBE_add, List.cons.injEq, and_true, true_and, Bool.not_false,
      Bool.true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (cases d1 <;> cases done1 <;> cases d2 <;> cases d3 <;> cases dB <;> cases xt <;>
      simp [lv1, lv2, lv3, lvB] <;> (try split_ifs) <;> (try simp_all) <;> (try omega) <;>
      (try (congr 1; omega)) <;>
      (try (rw [Bool.eq_iff_iff]; cases eA <;> cases eB <;> simp <;> omega)) <;>
      (try (simp [ofBitsLE_append, pow_succ, mul_two]; done)))
  · have h0 : decide (lv - t = 0) = true := by simp; omega
    simp only [hv, ↓reduceIte, h0]
    have e : lv - (t + 1) = lv - t := by omega
    simp [e]

/-! ### Rotating the accumulator into an output word -/

theorem carryOp_shlOp : ∀ (xs ys : List Bool),
    carryOp shlOp xs ys = (xs.headD false, if xs = [] then [] else xs.tail ++ [false])
  | [], _ => rfl
  | x :: xs, ys => by
    have ih := carryOp_shlOp xs ys.tail
    simp only [carryOp, shlOp, ih]
    cases xs <;> simp

theorem carryOp_orOp_E : ∀ ys : List Bool,
    (carryOp PortTM.orOp (ys ++ [false]) (List.replicate ys.length false ++ [true])).2 = ys ++ [true]
  | [] => rfl
  | y :: ys => by
    have ih := carryOp_orOp_E ys
    simp only [List.cons_append, List.length_cons, List.replicate_succ, carryOp, List.headD_cons,
      List.tail_cons, ih, PortTM.orOp, Bool.or_false]

/-- One rotation: shift the output word, append the first bit of the accumulator, shift it. -/
def outStep (o E A : Fin k) : Prog k :=
  .seq (.prim (.carry shlOp o o)) (.seq (cif A PortTM.orOp keepOp o E) (.prim (.carry shlOp A A)))

/-- `K` rotations, `K` the length of `U`, counted on `CK`. -/
def rotB (CK U o E A : Fin k) : Prog k := MatTM.cloop CK U (outStep o E A)

theorem run_outStep {o E A : Fin k} (hoE : o ≠ E) (hoA : o ≠ A) (hEA : E ≠ A) (s : Tape.Store k)
    (ys : List Bool) (b : Bool) (ac : List Bool) (hE : s E = List.replicate ys.length false ++ [true])
    (ho : s o = b :: ys) (hA : s A ≠ []) :
    run (outStep o E A) s =
      Function.update (Function.update s o (ys ++ [hd (s A)])) A ((s A).tail ++ [false]) := by
  have hA2 : (s A).tail ++ [false] ≠ [] := by simp
  funext t
  cases h : hd (s A) <;>
    simp [outStep, cif, run_seq, run_prim, run_ifBit, Prim.apply, carryOp_shlOp, Function.update_apply, ho, hE, h,
      hoE, hoA, hEA, hoE.symm, hoA.symm, hEA.symm, carryOp_keepOp, carryOp_orOp_E, hA] <;>
    split_ifs <;> simp_all

theorem run_rotB {CK U o E A : Fin k} (h1 : CK ≠ U) (h2 : CK ≠ o) (h3 : CK ≠ E) (h4 : CK ≠ A)
    (h5 : o ≠ E) (h6 : o ≠ A) (h7 : E ≠ A) (h8 : U ≠ o) (h9 : U ≠ A)
    (s : Tape.Store k) (hC : s CK = []) (hU : (s U).length = (s A).length)
    (hE : s E = List.replicate ((s o).length - 1) false ++ [true]) (hl : (s A).length ≤ (s o).length) :
    run (rotB CK U o E A) s = Function.update (Function.update s o ((s o).drop (s A).length ++ s A))
      A (List.replicate (s A).length false) := by
  generalize hout : s o = out at *
  generalize hac : s A = ac at *
  let G : ℕ → Tape.Store k := fun j => Function.update (Function.update s o (out.drop j ++ ac.take j))
    A (ac.drop j ++ List.replicate j false)
  have hG0 : G 0 = s := by
    funext t
    simp only [G, Function.update_apply, List.drop_zero, List.take_zero, List.append_nil,
      List.replicate_zero]
    split_ifs with h h' <;> subst_vars <;> simp_all
  have := MatTM.run_cloop CK U (outStep o E A) G s hG0 ?_ ?_
  · rw [rotB, this, hU]
    simp only [G, List.drop_length, List.take_length, List.nil_append]
  · simp [G, Function.update_apply, h2, h4, hC]
  · intro j hj w
    rw [hU] at hj
    have hjo : j < out.length := by omega
    have e1 : out.drop j = out[j] :: out.drop (j + 1) := List.drop_eq_getElem_cons hjo
    have e2 : ac.drop j = ac[j] :: ac.drop (j + 1) := List.drop_eq_getElem_cons hj
    have hSA : Function.update (G j) CK w A = ac[j] :: (ac.drop (j + 1) ++ List.replicate j false) := by
      rw [Function.update_of_ne (Ne.symm h4)]; simp only [G, Function.update_self, e2, List.cons_append]
    have hSo : Function.update (G j) CK w o = out[j] :: (out.drop (j + 1) ++ ac.take j) := by
      rw [Function.update_of_ne (Ne.symm h2)]
      simp only [G, Function.update_of_ne h6, Function.update_self, e1, List.cons_append]
    have hSE : Function.update (G j) CK w E =
        List.replicate (out.drop (j + 1) ++ ac.take j).length false ++ [true] := by
      rw [Function.update_of_ne (Ne.symm h3)]
      simp only [G, Function.update_of_ne h7, Function.update_of_ne (Ne.symm h5), hE]
      rw [show (out.drop (j + 1) ++ ac.take j).length = out.length - 1 by simp; omega]
    rw [run_outStep (ys := out.drop (j + 1) ++ ac.take j) (b := out[j]) (ac := ac) h5 h6 h7 _ hSE hSo
      (by rw [hSA]; simp), hSA]
    have et : ac.take (j + 1) = ac.take j ++ [ac[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
    funext t
    by_cases htA : t = A
    · subst htA
      simp only [G, Function.update_of_ne (Ne.symm h4), Function.update_self, List.replicate_succ',
        List.append_assoc, List.tail_cons]
    · by_cases hto : t = o
      · subst hto
        simp only [G, Function.update_of_ne htA, Function.update_of_ne (Ne.symm h2),
          Function.update_self, et, List.append_assoc, hd_cons]
      · by_cases htC : t = CK
        · subst htC
          simp only [G, Function.update_of_ne htA, Function.update_of_ne hto, Function.update_self]
        · simp only [G, Function.update_of_ne htA, Function.update_of_ne hto,
            Function.update_of_ne htC]

/-! ### One pass -/

/-- Set up a pass: the data, the decoder at its start and the target registers. -/
def initP : Prog 57 :=
  seqs (cp 8 5) [cp 7 5, cp 9 6, cp 10 44, cp 11 44, cp 12 44, cp 13 31, cp 14 55, cp 15 44,
    cp 16 32, cp 17 44, cp 18 44, cp 19 31, cp 20 56, cp 21 41, cp 22 42]

/-- Clear the words of a pass. -/
def clearP : Prog 57 :=
  seqs (cl 7) [cl 9, cl 10, cl 11, cl 12, cl 13, cl 14, cl 15, cl 16, cl 17, cl 18, cl 19, cl 20,
    cl 21, cl 22]

/-- One pass: decode, rotate the target entry into the output word `o` (with `E = 0 … 0 1`). -/
def pass (o E : Fin 57) : Prog 57 :=
  seqs initP [.loop 8 body, rotB 54 47 o E 21, clearP]

/-- The words between passes: every word of a pass blank. -/
def Sto.clr (s : Sto) : Sto :=
  { s with
    D := []
    C := []
    remL := []
    d1 := []
    done1 := []
    d2 := []
    remI := []
    passI := []
    d3 := []
    remJ := []
    passJ := []
    dB := []
    remB := []
    passB := []
    acc := []
    mkr := []
    xb := []
    a := []
    b := []
    c := []
    e := []
    f := []
    g := []
    h := []
    CK := [] }

/-- The decoder after the first `j` bits, cut at `lv`. -/
def stAt (eA eB : Bool) (ti tj lv : ℕ) (X : List Bool) (j : ℕ) : DS :=
  (X.take (min j lv)).foldl (lv1 eA eB ti tj) (DS.init [])

theorem stAt_succ (eA eB : Bool) (ti tj lv : ℕ) (X : List Bool) (j : ℕ) (hj : j < X.length) :
    stAt eA eB ti tj lv X (j + 1) =
      if j < lv then lv1 eA eB ti tj (stAt eA eB ti tj lv X j) (X.getD j false)
      else stAt eA eB ti tj lv X j := by
  unfold stAt
  split_ifs with h
  · rw [show min (j + 1) lv = min j lv + 1 by omega, List.take_add_one, List.foldl_append,
      List.getElem?_eq_getElem (by omega)]
    simp [show min j lv = j by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · rw [show min (j + 1) lv = min j lv by omega]

/-- The hypotheses on the words of a pass. -/
structure PassOK (s0 : Sto) (W sm sn K lv ti tj : ℕ) (eA eB : Bool) : Prop extends
    Frame s0 W sm sn lv ti tj where
  fl : s0.l = Component.bitsBE W lv
  fti : s0.ti = Component.bitsBE sm ti
  fzK : s0.zK = Component.bitsBE K 0
  fmk0 : s0.mk0 = Component.bitsBE K 1
  fT1 : s0.T1 = [true]
  fF1 : s0.F1 = [false]
  fpI : s0.pI = [!eA]
  fpB : s0.pB = [!eB]
  fUK : s0.UK = List.replicate K true

theorem run_decode (s0 : Sto) {W sm sn K lv ti tj : ℕ} {eA eB : Bool}
    (hp : PassOK s0 W sm sn K lv ti tj eA eB) :
    run (.seq initP (.loop 8 body)) (ofList s0.clr.toL) =
      ofList (enc s0.clr W sm sn K lv ti tj eA eB (stAt eA eB ti tj lv s0.x s0.x.length)
        s0.x.length).toL := by
  have hi : lrun initP s0.clr.toL =
      (enc { s0.clr with C := s0.x } W sm sn K lv ti tj eA eB (stAt eA eB ti tj lv s0.x 0) 0).toL := by
    simp only [initP, seqs, lrun_seq, lrun_prim, KeyEqTM.lapply, Sto.toL, Sto.clr, enc, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
      List.set_cons_succ, List.set_cons_zero, hp.fl, hp.fti, hp.ftj, hp.fzK, hp.fmk0, hp.fT1, hp.fF1,
      hp.fpI, hp.fpB, stAt, Nat.zero_min, List.take_zero, List.foldl_nil, DS.init, Nat.sub_zero,
      List.drop_zero, List.length_nil, pow_zero, Nat.lt_irrefl, decide_false, Bool.or_false,
      Nat.not_lt_zero, ofBitsLE, List.foldr_nil, Nat.zero_mod, PortTM.bitsBE_mod]
  rw [run_seq, run_lrun _ rfl _ (length_toL _), hi]
  have hf : ∀ w, Frame { s0.clr with C := w } W sm sn lv ti tj := fun w =>
    ⟨hp.fzW, hp.foneW, hp.fzM, hp.foneM, hp.fzN, hp.foneN, hp.ftj, hp.hlv, hp.hti, hp.htj⟩
  let G : ℕ → Tape.Store 57 := fun j =>
    ofList (enc s0.clr W sm sn K lv ti tj eA eB (stAt eA eB ti tj lv s0.x j) j).toL
  have hu : ∀ j w, Function.update (G j) 8 w =
      ofList (enc { s0.clr with C := w } W sm sn K lv ti tj eA eB (stAt eA eB ti tj lv s0.x j) j).toL :=
    fun j w => by rw [update_ofList _ _ _ (by rw [length_toL]; decide)]; rfl
  have := MatTM.run_loop_G 8 body G s0.x fun j hj w => by
    rw [hu, hu, run_lrun _ loopFree_body _ (length_toL _), step _ eA eB (hf w) _ j hj,
      stAt_succ eA eB ti tj lv s0.x j hj]
    try rfl
  rw [← hu 0 s0.x, this, hu]
  rfl

theorem stAt_E (eA eB : Bool) (ti tj lv : ℕ) (X : List Bool) :
    (stAt eA eB ti tj lv X X.length).E =
      (if eA then wordAt tj (wordAt ti (unframeW (X.take lv)).1) else []) ++
        (if eB then wordAt ti (unframeW (X.take lv)).2 else []) := by
  have e : X.take (min X.length lv) = X.take lv := by
    rcases le_total X.length lv with h | h
    · rw [Nat.min_eq_left h, List.take_length, List.take_of_length_le h]
    · rw [Nat.min_eq_right h]
  rw [stAt, e, decode]
  simp

/-- The value of an entry of `A`. -/
def valA (K lv ti tj : ℕ) (X : List Bool) : ℕ :=
  ofBitsLE (wordAt tj (wordAt ti (unframeW (X.take lv)).1)) % 2 ^ K

/-- The value of an entry of `b`. -/
def valB (K lv ti : ℕ) (X : List Bool) : ℕ := ofBitsLE (wordAt ti (unframeW (X.take lv)).2) % 2 ^ K

theorem run_passA (s0 : Sto) {W sm sn K lv ti tj : ℕ} (hp : PassOK s0 W sm sn K lv ti tj true false)
    (hE : s0.EA = List.replicate (s0.outA.length - 1) false ++ [true]) (hK : K ≤ s0.outA.length) :
    run (pass 33 45) (ofList s0.clr.toL) =
      ofList { s0 with outA := s0.outA.drop K ++ Component.bitsBE K (valA K lv ti tj s0.x) }.clr.toL := by
  have hd := run_decode s0 hp
  rw [run_seq] at hd
  simp only [pass, seqs, run_seq]
  rw [hd, run_rotB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) _ rfl
    (by simp [Sto.toL, enc, Sto.clr, hp.fUK]) (by simp [Sto.toL, enc, Sto.clr, hE])
    (by simp [Sto.toL, enc, Sto.clr, hK])]
  simp only [ofList_apply]
  rw [update_ofList _ _ _ (by rw [length_toL]; decide), update_ofList _ _ _ (by simp [length_toL]),
    run_lrun _ rfl _ (by simp [length_toL])]
  simp only [clearP, seqs, lrun_seq, lrun_prim, KeyEqTM.lapply, Sto.toL, Sto.clr, enc, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
    List.set_cons_succ, List.set_cons_zero, List.length_cons, Component.length_bitsBE, stAt_E, valA]
  simp

theorem run_passB (s0 : Sto) {W sm sn K lv ti tj : ℕ} (hp : PassOK s0 W sm sn K lv ti tj false true)
    (hE : s0.EB = List.replicate (s0.outB.length - 1) false ++ [true]) (hK : K ≤ s0.outB.length) :
    run (pass 34 46) (ofList s0.clr.toL) =
      ofList { s0 with outB := s0.outB.drop K ++ Component.bitsBE K (valB K lv ti s0.x) }.clr.toL := by
  have hd := run_decode s0 hp
  rw [run_seq] at hd
  simp only [pass, seqs, run_seq]
  rw [hd, run_rotB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) _ rfl
    (by simp [Sto.toL, enc, Sto.clr, hp.fUK]) (by simp [Sto.toL, enc, Sto.clr, hE])
    (by simp [Sto.toL, enc, Sto.clr, hK])]
  simp only [ofList_apply]
  rw [update_ofList _ _ _ (by rw [length_toL]; decide), update_ofList _ _ _ (by simp [length_toL]),
    run_lrun _ rfl _ (by simp [length_toL])]
  simp only [clearP, seqs, lrun_seq, lrun_prim, KeyEqTM.lapply, Sto.toL, Sto.clr, enc, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
    List.set_cons_succ, List.set_cons_zero, List.length_cons, Component.length_bitsBE, stAt_E, valB]
  simp

/-! ### The passes over the entries -/

def colBody : Prog 57 := .seq (pass 33 45) (cr addBit 32 40)
def rowBody : Prog 57 := seqs (cp 53 49) [.loop 53 colBody, cr addBit 31 38, cp 32 39]
/-- The entries of `A`, row by row. -/
def preA : Prog 57 := seqs (cp 31 37) [cp 32 39, cp 55 44, cp 56 43, cp 52 48]
def phaseA : Prog 57 := .seq preA (.loop 52 rowBody)
def bBody : Prog 57 := .seq (pass 34 46) (cr addBit 31 38)
/-- The entries of `b`. -/
def preB : Prog 57 := seqs (cp 31 37) [cp 32 39, cp 55 43, cp 56 44, cp 52 48]
def phaseB : Prog 57 := .seq preB (.loop 52 bBody)

/-- The words that stay put during the passes. -/
structure Glob (t : Sto) (W sm sn K lv m n : ℕ) : Prop where
  gzW : t.zW = Component.bitsBE W 0
  goneW : t.oneW = Component.bitsBE W 1
  gzM : t.zM = Component.bitsBE sm 0
  goneM : t.oneM = Component.bitsBE sm 1
  gzN : t.zN = Component.bitsBE sn 0
  goneN : t.oneN = Component.bitsBE sn 1
  gl : t.l = Component.bitsBE W lv
  gzK : t.zK = Component.bitsBE K 0
  gmk0 : t.mk0 = Component.bitsBE K 1
  gT1 : t.T1 = [true]
  gF1 : t.F1 = [false]
  gUK : t.UK = List.replicate K true
  gUm : t.Um = List.replicate m true
  gUn : t.Un = List.replicate n true
  gEA : t.EA = List.replicate (m * n * K - 1) false ++ [true]
  gEB : t.EB = List.replicate (m * K - 1) false ++ [true]
  glv : lv < 2 ^ W
  gm : m < 2 ^ sm
  gn : n < 2 ^ sn

/-- The output word after `q` entries. -/
def outq (L K : ℕ) (vals : ℕ → ℕ) (q : ℕ) : List Bool :=
  List.replicate (L - q * K) false ++ (List.range q).flatMap fun p => Component.bitsBE K (vals p)

theorem length_outq {L K : ℕ} (vals : ℕ → ℕ) {q : ℕ} (hq : q * K ≤ L) :
    (outq L K vals q).length = L := by
  simp [outq, List.length_flatMap, Component.length_bitsBE]; omega

theorem outq_succ {L K : ℕ} (vals : ℕ → ℕ) {q : ℕ} (hq : (q + 1) * K ≤ L) :
    (outq L K vals q).drop K ++ Component.bitsBE K (vals q) = outq L K vals (q + 1) := by
  simp only [outq, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  rw [List.drop_append_of_le_length (by simp; rw [Nat.add_mul] at hq; omega), List.drop_replicate,
    List.append_assoc]
  congr 2
  rw [Nat.add_mul]; omega

theorem addBit_succ (w j : ℕ) (h : j + 1 < 2 ^ w) :
    (carryOp addBit (Component.bitsBE w j) (Component.bitsBE w 1)).2 = Component.bitsBE w (j + 1) := by
  rw [bitsBE_add, Nat.mod_eq_of_lt h]

/-- The values of the entries of `A`, in order. -/
def valsA (n K lv : ℕ) (X : List Bool) (p : ℕ) : ℕ := valA K lv (p / n) (p % n) X
/-- The values of the entries of `b`. -/
def valsB (K lv : ℕ) (X : List Bool) (p : ℕ) : ℕ := valB K lv p X

theorem ofList_update53 (t : Sto) (w : List Bool) :
    Function.update (ofList t.toL : Tape.Store 57) 53 w = ofList { t with C2 := w }.toL := by
  rw [update_ofList _ _ _ (by rw [length_toL]; decide)]; rfl

theorem ofList_update52 (t : Sto) (w : List Bool) :
    Function.update (ofList t.toL : Tape.Store 57) 52 w = ofList { t with C1 := w }.toL := by
  rw [update_ofList _ _ _ (by rw [length_toL]; decide)]; rfl

/-- The words during the entries of `A`. -/
def stA (t : Sto) (tj outA C2 : List Bool) : Sto := { t with tj := tj, outA := outA, C2 := C2 }

theorem run_colLoop (t : Sto) {W sm sn K lv m n i : ℕ} (hg : Glob t W sm sn K lv m n) (hi : i < m)
    (hti : t.ti = Component.bitsBE sm i) (hpI : t.pI = [false]) (hpB : t.pB = [true]) :
    run (.loop 53 colBody) (ofList (stA t.clr (Component.bitsBE sn 0)
        (outq (m * n * K) K (valsA n K lv t.x) (i * n)) (List.replicate n true)).toL) =
      ofList (stA t.clr (Component.bitsBE sn n) (outq (m * n * K) K (valsA n K lv t.x) (i * n + n)) []).toL := by
  let G : ℕ → Tape.Store 57 := fun j => ofList (stA t.clr (Component.bitsBE sn j)
    (outq (m * n * K) K (valsA n K lv t.x) (i * n + j)) []).toL
  have := MatTM.run_loop_G 53 colBody G (List.replicate n true) fun j hj w => by
    simp only [List.length_replicate] at hj
    have hq : (i * n + j + 1) * K ≤ m * n * K := by
      apply Nat.mul_le_mul_right; nlinarith
    simp only [G, ofList_update53, colBody, run_seq]
    have hp : PassOK (stA t (Component.bitsBE sn j) (outq (m * n * K) K (valsA n K lv t.x) (i * n + j)) w)
        W sm sn K lv i j true false :=
      { fzW := hg.gzW, foneW := hg.goneW, fzM := hg.gzM, foneM := hg.goneM, fzN := hg.gzN,
        foneN := hg.goneN, ftj := rfl, hlv := hg.glv, hti := by have := hg.gm; omega,
        htj := by have := hg.gn; omega, fl := hg.gl, fti := hti, fzK := hg.gzK, fmk0 := hg.gmk0,
        fT1 := hg.gT1, fF1 := hg.gF1, fpI := hpI, fpB := hpB, fUK := hg.gUK }
    have hr := run_passA _ hp (by
      simp only [stA, hg.gEA]; rw [length_outq _ (by nlinarith)]) (by
      simp only [stA]; rw [length_outq _ (by nlinarith)]
      exact (Nat.le_mul_of_pos_left K (by omega)).trans hq)
    have e1 : (ofList { stA t.clr (Component.bitsBE sn j)
        (outq (m * n * K) K (valsA n K lv t.x) (i * n + j)) [] with C2 := w }.toL : Tape.Store 57) =
        ofList (stA t (Component.bitsBE sn j)
          (outq (m * n * K) K (valsA n K lv t.x) (i * n + j)) w).clr.toL := rfl
    rw [e1, hr, run_lrun _ rfl _ (length_toL _)]
    simp only [lrun_prim, KeyEqTM.lapply, Sto.toL, Sto.clr, stA, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
      List.set_cons_succ, List.set_cons_zero, hg.goneN, addBit_succ sn j (by have := hg.gn; omega)]
    have ev : valsA n K lv t.x (i * n + j) = valA K lv i j t.x := by
      have hn : 0 < n := by omega
      simp only [valsA]
      rw [show i * n + j = j + n * i by ring, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]
    rw [← ev, outq_succ _ hq, Nat.add_assoc]
  have e0 : (ofList (stA t.clr (Component.bitsBE sn 0) (outq (m * n * K) K (valsA n K lv t.x) (i * n))
      (List.replicate n true)).toL : Tape.Store 57) = Function.update (G 0) 53 (List.replicate n true) := by
    simp only [G, ofList_update53, Nat.add_zero]; rfl
  rw [e0, this]
  simp only [G, ofList_update53, List.length_replicate]
  rfl

/-- The words of the phases. -/
def stP (t : Sto) (ti tj pI pB outA outB C1 : List Bool) : Sto :=
  { t with ti := ti, tj := tj, pI := pI, pB := pB, outA := outA, outB := outB, C1 := C1 }

theorem set52 (L : List (List Bool)) (v : List Bool) (h : L.length = 57) :
    (ofList (L.set 52 v) : Tape.Store 57) = Function.update (ofList L) 52 v :=
  (update_ofList L 52 v (by rw [h]; decide)).symm

theorem run_phaseA (t : Sto) {W sm sn K lv m n : ℕ} (hg : Glob t W sm sn K lv m n)
    (hA : t.outA = List.replicate (m * n * K) false) (hC2 : t.C2 = []) :
    run phaseA (ofList t.clr.toL) =
      ofList (stP t.clr (Component.bitsBE sm m) (Component.bitsBE sn 0) [false] [true]
        (outq (m * n * K) K (valsA n K lv t.x) (m * n)) t.outB []).toL := by
  let G : ℕ → Tape.Store 57 := fun i => ofList (stP t.clr (Component.bitsBE sm i) (Component.bitsBE sn 0) [false] [true]
    (outq (m * n * K) K (valsA n K lv t.x) (i * n)) t.outB []).toL
  have hpre : lrun preA t.clr.toL =
      (stP t.clr (Component.bitsBE sm 0) (Component.bitsBE sn 0) [false] [true]
        (outq (m * n * K) K (valsA n K lv t.x) (0 * n)) t.outB []).toL.set 52 (List.replicate m true) := by
    simp only [preA, seqs, lrun_seq, lrun_prim, KeyEqTM.lapply, Sto.toL, Sto.clr, stP, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
      List.set_cons_succ, List.set_cons_zero, hg.gzM, hg.gzN, hg.gF1, hg.gT1, hg.gUm, outq,
      Nat.zero_mul, Nat.sub_zero, List.range_zero, List.flatMap_nil, List.append_nil, hA]
  have := MatTM.run_loop_G 52 rowBody G (List.replicate m true) fun i hi w => by
    simp only [List.length_replicate] at hi
    simp only [G, ofList_update52, rowBody, seqs, run_seq]
    rw [run_lrun _ rfl _ (length_toL _)]
    have e1 : lrun (k := 57) (cp 53 49) ({ stP t.clr (Component.bitsBE sm i) (Component.bitsBE sn 0) [false] [true]
        (outq (m * n * K) K (valsA n K lv t.x) (i * n)) t.outB [] with C1 := w }).toL =
        (stA (stP t (Component.bitsBE sm i) (Component.bitsBE sn 0) [false] [true] t.outA t.outB w).clr
          (Component.bitsBE sn 0) (outq (m * n * K) K (valsA n K lv t.x) (i * n)) (List.replicate n true)).toL := by
      simp only [lrun_prim, KeyEqTM.lapply, Sto.toL, Sto.clr, stP, stA, Fin.isValue,
        Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
        List.set_cons_succ, List.set_cons_zero, hg.gUn, hC2]
    have hg' : Glob (stP t (Component.bitsBE sm i) (Component.bitsBE sn 0) [false] [true] t.outA t.outB w)
        W sm sn K lv m n := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ := hg
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩
    have hc : run (loop 53 colBody) (ofList (stA (stP t (Component.bitsBE sm i) (Component.bitsBE sn 0) [false] [true]
        t.outA t.outB w).clr (Component.bitsBE sn 0) (outq (m * n * K) K (valsA n K lv t.x) (i * n))
        (List.replicate n true)).toL) =
        ofList (stA (stP t (Component.bitsBE sm i) (Component.bitsBE sn 0) [false] [true] t.outA t.outB w).clr
          (Component.bitsBE sn n) (outq (m * n * K) K (valsA n K lv t.x) (i * n + n)) []).toL :=
      run_colLoop _ hg' hi rfl rfl rfl
    rw [e1, hc, run_lrun _ rfl _ (length_toL _)]
    simp only [seqs, lrun_seq, lrun_prim, KeyEqTM.lapply, Sto.toL, Sto.clr, stP, stA, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
      List.set_cons_succ, List.set_cons_zero, hg.goneM, hg.gzN,
      addBit_succ sm i (by have := hg.gm; omega), Nat.succ_mul]
    rw [run_lrun _ rfl _ (by rfl)]
    simp only [lrun_prim, KeyEqTM.lapply, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      List.getD_cons_succ, List.getD_cons_zero, List.set_cons_succ, List.set_cons_zero]
    rw [hC2]
  rw [phaseA, run_seq, run_lrun _ rfl _ (length_toL _), hpre, set52 _ _ (length_toL _)]
  refine this.trans ?_
  simp only [G, ofList_update52, List.length_replicate]
  rfl

theorem run_phaseB (t : Sto) {W sm sn K lv m n : ℕ} (hg : Glob t W sm sn K lv m n)
    (hB : t.outB = List.replicate (m * K) false) :
    run phaseB (ofList t.clr.toL) =
      ofList (stP t.clr (Component.bitsBE sm m) (Component.bitsBE sn 0) [true] [false] t.outA
        (outq (m * K) K (valsB K lv t.x) m) []).toL := by
  let G : ℕ → Tape.Store 57 := fun i => ofList (stP t.clr (Component.bitsBE sm i) (Component.bitsBE sn 0) [true] [false]
    t.outA (outq (m * K) K (valsB K lv t.x) i) []).toL
  have hpre : lrun preB t.clr.toL = ((stP t.clr (Component.bitsBE sm 0) (Component.bitsBE sn 0) [true] [false]
        t.outA (outq (m * K) K (valsB K lv t.x) 0) []).toL).set 52 (List.replicate m true) := by
    simp only [preB, seqs, lrun_seq, lrun_prim, KeyEqTM.lapply, Sto.toL, Sto.clr, stP, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
      List.set_cons_succ, List.set_cons_zero, hg.gzM, hg.gzN, hg.gF1, hg.gT1, hg.gUm, outq,
      Nat.zero_mul, Nat.sub_zero, List.range_zero, List.flatMap_nil, List.append_nil, hB]
  have := MatTM.run_loop_G 52 bBody G (List.replicate m true) fun i hi w => by
    simp only [List.length_replicate] at hi
    have hq : (i + 1) * K ≤ m * K := Nat.mul_le_mul_right _ hi
    simp only [G, ofList_update52, bBody, run_seq]
    have hp : PassOK (stP t (Component.bitsBE sm i) (Component.bitsBE sn 0) [true] [false] t.outA
        (outq (m * K) K (valsB K lv t.x) i) w) W sm sn K lv i 0 false true :=
      { fzW := hg.gzW, foneW := hg.goneW, fzM := hg.gzM, foneM := hg.goneM, fzN := hg.gzN,
        foneN := hg.goneN, ftj := rfl, hlv := hg.glv, hti := by have := hg.gm; omega,
        htj := Nat.two_pow_pos _, fl := hg.gl, fti := rfl, fzK := hg.gzK, fmk0 := hg.gmk0,
        fT1 := hg.gT1, fF1 := hg.gF1, fpI := rfl, fpB := rfl, fUK := hg.gUK }
    have hr := run_passB _ hp (by
      simp only [stP, hg.gEB]; rw [length_outq _ (by nlinarith)]) (by
      simp only [stP]; rw [length_outq _ (by nlinarith)]
      exact (Nat.le_mul_of_pos_left K (by omega)).trans hq)
    have e1 : (ofList { stP t.clr (Component.bitsBE sm i) (Component.bitsBE sn 0) [true] [false] t.outA
        (outq (m * K) K (valsB K lv t.x) i) [] with C1 := w }.toL : Tape.Store 57) =
        ofList (stP t (Component.bitsBE sm i) (Component.bitsBE sn 0) [true] [false] t.outA
          (outq (m * K) K (valsB K lv t.x) i) w).clr.toL := rfl
    rw [e1, hr, run_lrun _ rfl _ (length_toL _)]
    simp only [lrun_prim, KeyEqTM.lapply, Sto.toL, Sto.clr, stP, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
      List.set_cons_succ, List.set_cons_zero, hg.goneM, addBit_succ sm i (by have := hg.gm; omega)]
    rw [show valB K lv i t.x = valsB K lv t.x i from rfl, outq_succ _ hq]
  rw [phaseB, run_seq, run_lrun _ rfl _ (length_toL _), hpre, set52 _ _ (length_toL _)]
  refine this.trans ?_
  simp only [G, ofList_update52, List.length_replicate]
  rfl

/-! ### The whole program -/

/-- The words at the start. -/
def s0 (A0 A1 A2 A3 A4 X Lw : List Bool) : Sto := ⟨A0, A1, A2, A3, A4, X, Lw, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

/-- The words after the setup. -/
def tP (A0 A1 A2 A3 A4 X Lw : List Bool) (m n K : ℕ) : Sto :=
  ⟨A0, A1, A2, A3, A4, X, Lw, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], List.replicate (n * (m * K)) false, [], [], [], [], [], [], [], [], [], [], [], [], [], List.replicate K true, List.replicate m true, List.replicate n true, List.replicate (m * K) false, [], [], [], [], [], []⟩

/-- The words before the passes. -/
def tS (A0 A1 A2 A3 A4 X Lw : List Bool) (W sm sn m n K : ℕ) : Sto :=
  ⟨A0, A1, A2, A3, A4, X, Lw, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], List.replicate (m * n * K) false, List.replicate (m * K) false, Component.bitsBE W 0, Component.bitsBE W 1, Component.bitsBE sm 0, Component.bitsBE sm 1, Component.bitsBE sn 0, Component.bitsBE sn 1, Component.bitsBE K 0, Component.bitsBE K 1, [true], [false], List.replicate (m * n * K - 1) false ++ [true], List.replicate (m * K - 1) false ++ [true], List.replicate K true, List.replicate m true, List.replicate n true, List.replicate (m * K) false, List.replicate (m * n * K) false, [], [], [], [], []⟩

/-- Unary counters and the zero templates. -/
def setup : Prog 57 :=
  seqs (unaryB 2 51 52 47 53) [unaryB 0 51 52 48 53, unaryB 1 51 52 49 53, MatTM.tmplB 52 53 48 47 50,
    MatTM.tmplB 52 53 49 50 33]

/-- The digit operation writing `0`. -/
def zOp : DigitOp := fun _ _ _ => (false, false)

theorem carryOp_zOp : ∀ (xs ys : List Bool), (carryOp zOp xs ys).2 = List.replicate xs.length false
  | [], _ => rfl
  | x :: xs, ys => by
    simp only [carryOp, zOp, carryOp_zOp xs ys.tail, List.length_cons, List.replicate_succ]

/-- `e := 0 … 0 1` with the length of `i` (at least one bit). -/
def mkE (i e : Fin 57) : Prog 57 :=
  .ifBlank i (.prim (.eq i i e)) (.seq (cp e i) (cr KeyEqTM.oneOp e e))

theorem lrun_mkE (i e : Fin 57) (hie : i ≠ e) (l : List (List Bool)) (hl : l.length = 57) :
    lrun (mkE i e) l = l.set e (List.replicate ((l.getD i []).length - 1) false ++ [true]) := by
  simp only [mkE, lrun, lrun_seq, lrun_prim, KeyEqTM.lapply]
  split_ifs with h
  · rw [h]; simp
  · have he : (e : ℕ) < l.length := by omega
    have he' : (e : ℕ) < (l.set e (l[(i : ℕ)]?.getD [])).length := by simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self he', Option.getD_some, List.set_set]
    rw [(KeyEqTM.carryOp_oneOp _ _).2]
    congr 1
    obtain ⟨w, hw⟩ : ∃ w, (l[(i : ℕ)]?.getD []) = w := ⟨_, rfl⟩
    rw [List.getD_eq_getElem?_getD, hw] at h
    rw [hw]
    cases w with
    | nil => exact absurd rfl h
    | cons b w => rw [List.getElem?_set_self he]; simp [List.replicate_succ]

/-- The constant words. -/
def consts : Prog 57 :=
  seqs (cp 34 50) [cp 51 33, mkE 33 45, mkE 34 46, cp 35 6, cr zOp 35 35, cp 36 6,
    cr KeyEqTM.oneOp 36 36, cp 37 0, cr zOp 37 37, cp 38 0, cr KeyEqTM.oneOp 38 38, cp 39 1,
    cr zOp 39 39, cp 40 1, cr KeyEqTM.oneOp 40 40, cp 41 47, cr zOp 41 41, cp 42 47,
    cr KeyEqTM.oneOp 42 42, .prim (.eq 5 5 43), cp 44 43, cr zOp 44 44]

/-- Rounds over the data, `K` and `n`, whatever the parameters (for the lower bound). -/
def pad : Prog 57 :=
  seqs (cp 52 5) [.loop 52 (cl 23), cp 52 47, .loop 52 (cl 23), cp 52 49, .loop 52 (cl 23)]

/-- The outputs on tapes `0` and `1`, every other tape blank. -/
def fin : Prog 57 := seqs (cp 0 33) [cp 1 34, cl 2, cl 3, cl 4, cl 5, cl 6, cl 7, cl 8, cl 9, cl 10, cl 11, cl 12, cl 13, cl 14, cl 15, cl 16, cl 17, cl 18, cl 19, cl 20, cl 21, cl 22, cl 23, cl 24, cl 25, cl 26, cl 27, cl 28, cl 29, cl 30, cl 31, cl 32, cl 33, cl 34, cl 35, cl 36, cl 37, cl 38, cl 39, cl 40, cl 41, cl 42, cl 43, cl 44, cl 45, cl 46, cl 47, cl 48, cl 49, cl 50, cl 51, cl 52, cl 53, cl 54, cl 55, cl 56]

def main : Prog 57 := seqs pad [phaseA, phaseB]

def rest : Prog 57 := .seq consts (.seq main fin)

def prog : Prog 57 := .seq setup rest

theorem run_unaryB' (L : List (List Bool)) (hL : L.length = 57) (src dst : Fin 57)
    (h1 : src ≠ 51) (h2 : src ≠ 52) (h3 : src ≠ dst) (h4 : src ≠ 53) (h6 : (51 : Fin 57) ≠ dst)
    (h8 : (52 : Fin 57) ≠ dst) (h10 : dst ≠ 53) (h51 : L.getD 51 [] = []) (h52 : L.getD 52 [] = [])
    (h53 : L.getD 53 [] = []) (hd : L.getD dst [] = []) :
    run (unaryB src 51 52 dst 53) (ofList L) =
      ofList (L.set dst (List.replicate (bitsVal (L.getD src [])) true)) := by
  rw [run_unaryB h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 _ h51 h52 hd h53,
    update_ofList _ _ _ (by omega)]
  rfl

theorem run_tmplB' (L : List (List Bool)) (hL : L.length = 57) (X Y U : Fin 57)
    (h2 : (52 : Fin 57) ≠ Y) (h3 : (52 : Fin 57) ≠ U) (h4 : (53 : Fin 57) ≠ U) (h5 : Y ≠ U)
    (h52 : L.getD 52 [] = []) (h53 : L.getD 53 [] = []) :
    run (MatTM.tmplB 52 53 X Y U) (ofList L) =
      ofList (L.set U (L.getD U [] ++
        List.replicate ((L.getD X []).length * (L.getD Y []).length) false)) := by
  rw [MatTM.run_tmplB (by decide) h2 h3 h4 h5 _ h52 h53, update_ofList _ _ _ (by omega)]
  rfl

theorem run_setup (A0 A1 A2 A3 A4 X Lw : List Bool) {m n K : ℕ} (hm : bitsVal A0 = m)
    (hn : bitsVal A1 = n) (hK : bitsVal A2 = K) :
    run setup (ofList (s0 A0 A1 A2 A3 A4 X Lw).toL) = ofList (tP A0 A1 A2 A3 A4 X Lw m n K).toL := by
  simp only [setup, seqs, run_seq]
  rw [run_unaryB' _ rfl 2 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl rfl]
  rw [run_unaryB' _ (by simp [Sto.toL]) 0 48 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl]
  rw [run_unaryB' _ (by simp [Sto.toL]) 1 49 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl]
  rw [run_tmplB' _ (by simp [Sto.toL]) 48 47 50 (by decide) (by decide) (by decide) (by decide) rfl rfl]
  rw [run_tmplB' _ (by simp [Sto.toL]) 49 50 33 (by decide) (by decide) (by decide) (by decide) rfl rfl]
  simp only [s0, tP, Sto.toL, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ,
    List.getD_cons_zero, List.set_cons_succ, List.set_cons_zero, hm, hn, hK, List.length_replicate,
    List.nil_append]
  done

theorem bitsBE_one_E (W : ℕ) : Component.bitsBE W 1 = (List.replicate W false ++ [true]).tail := by
  rw [← PortTM.bitsBE_mod, ← PortTM.bitsVal_E, bitsBE_bitsVal (PortTM.length_E W)]

theorem lrun_consts (A0 A1 A2 A3 A4 X Lw : List Bool) (m n K : ℕ) :
    lrun consts (tP A0 A1 A2 A3 A4 X Lw m n K).toL =
      (tS A0 A1 A2 A3 A4 X Lw Lw.length A0.length A1.length m n K).toL := by
  simp only [consts, seqs, lrun_seq]
  rw [lrun_mkE _ _ (by decide) _ (by simp [length_lrun, Sto.toL])]
  rw [lrun_mkE _ _ (by decide) _ (by simp [length_lrun, Sto.toL])]
  simp only [lrun_prim, KeyEqTM.lapply, tP, tS, Sto.toL, Fin.isValue, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero, List.set_cons_succ, List.set_cons_zero,
    List.length_replicate, carryOp_zOp, (KeyEqTM.carryOp_oneOp _ _).2, bitsBE_one_E,
    PortTM.bitsBE_zero, Component.length_bitsBE, decide_true, List.length_cons, List.length_nil]
  rw [show n * (m * K) = m * n * K by ring]
  rfl

theorem run_loop_cl (L : List (List Bool)) (hL : L.length = 57) (h23 : L.getD 23 [] = []) :
    run (.loop 52 (cl 23) : Prog 57) (ofList L) = ofList (L.set 52 []) := by
  have := MatTM.run_loop_G (k := 57) 52 (cl 23) (fun _ => ofList L) (L.getD 52 []) fun j _ w => by
    funext i
    simp only [run_prim, Prim.apply, Function.update_apply]
    split_ifs with h1 h2 <;> subst_vars <;> simp_all
  rw [show Function.update (ofList L : Tape.Store 57) 52 (L.getD 52 []) = ofList L from
    Function.update_eq_self _ _] at this
  rw [this, update_ofList _ _ _ (by omega)]
  rfl

theorem set52_self (L : List (List Bool)) (hL : L.length = 57) (h52 : L.getD 52 [] = []) :
    L.set 52 [] = L := by
  have hlen : 52 < L.length := by omega
  have : L[52] = [] := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] using h52
  rw [← this]
  exact List.set_getElem_self hlen

theorem run_pad (L : List (List Bool)) (hL : L.length = 57) (h23 : L.getD 23 [] = [])
    (h52 : L.getD 52 [] = []) : run pad (ofList L) = ofList L := by
  have h23' : L[23]?.getD [] = [] := by rw [← List.getD_eq_getElem?_getD]; exact h23
  simp only [pad, seqs, run_seq]
  rw [KeyEqTM.run_prim_ofList _ _ hL, run_loop_cl _ (by rw [length_lapply, hL])
    (by simp [KeyEqTM.lapply, List.getD_eq_getElem?_getD, List.getElem?_set, h23'])]
  rw [KeyEqTM.run_prim_ofList _ _ (by simp [KeyEqTM.lapply, hL]), run_loop_cl _ (by simp [KeyEqTM.lapply, hL])
    (by simp [KeyEqTM.lapply, List.getD_eq_getElem?_getD, List.getElem?_set, h23'])]
  rw [KeyEqTM.run_prim_ofList _ _ (by simp [KeyEqTM.lapply, hL]), run_loop_cl _ (by simp [KeyEqTM.lapply, hL])
    (by simp [KeyEqTM.lapply, List.getD_eq_getElem?_getD, List.getElem?_set, h23'])]
  simp only [KeyEqTM.lapply, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.set_set]
  rw [set52_self L hL h52]

theorem ofList_append_nil (l : List (List Bool)) (j : ℕ) :
    (ofList (l ++ List.replicate j []) : Tape.Store 57) = ofList l := by
  funext i
  simp only [ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h
  · rfl
  · have : l[(i : ℕ)]? = none := List.getElem?_eq_none (by omega)
    simp only [this, List.getElem?_replicate]
    split_ifs <;> rfl

theorem run_prog (A0 A1 A2 A3 A4 X Lw : List Bool) {W sm sn m n K lv : ℕ} (hm : bitsVal A0 = m)
    (hn : bitsVal A1 = n) (hK : bitsVal A2 = K) (hsm : A0.length = sm) (hsn : A1.length = sn)
    (hW : Lw.length = W) (hl : Lw = Component.bitsBE W lv) (hlv : lv < 2 ^ W) (hmm : m < 2 ^ sm)
    (hnn : n < 2 ^ sn) :
    run prog (ofList (s0 A0 A1 A2 A3 A4 X Lw).toL) =
      ofList [outq (m * n * K) K (valsA n K lv X) (m * n), outq (m * K) K (valsB K lv X) m] := by
  have hc : lrun consts (tP A0 A1 A2 A3 A4 X Lw m n K).toL =
      (tS A0 A1 A2 A3 A4 X Lw W sm sn m n K).toL := by
    rw [lrun_consts]; subst hsm hsn hW; rfl
  have hg : Glob (tS A0 A1 A2 A3 A4 X Lw W sm sn m n K) W sm sn K lv m n :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlv, hmm, hnn⟩
  simp only [prog, rest, main, seqs, run_seq]
  rw [run_setup _ _ _ _ _ _ _ hm hn hK, run_lrun consts rfl _ (length_toL _), hc,
    run_pad _ (length_toL _) rfl rfl]
  rw [show (ofList (tS A0 A1 A2 A3 A4 X Lw W sm sn m n K).toL : Tape.Store 57) =
    ofList (tS A0 A1 A2 A3 A4 X Lw W sm sn m n K).clr.toL from rfl, run_phaseA _ hg rfl rfl]
  have hg2 : Glob (stP (tS A0 A1 A2 A3 A4 X Lw W sm sn m n K).clr (Component.bitsBE sm m) (Component.bitsBE sn 0)
      [false] [true] (outq (m * n * K) K (valsA n K lv X) (m * n))
      (List.replicate (m * K) false) []) W sm sn K lv m n :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlv, hmm, hnn⟩
  rw [show (ofList (stP (tS A0 A1 A2 A3 A4 X Lw W sm sn m n K).clr (Component.bitsBE sm m) (Component.bitsBE sn 0)
      [false] [true] (outq (m * n * K) K (valsA n K lv (tS A0 A1 A2 A3 A4 X Lw W sm sn m n K).x) (m * n))
      (tS A0 A1 A2 A3 A4 X Lw W sm sn m n K).outB []).toL : Tape.Store 57) =
    ofList (stP (tS A0 A1 A2 A3 A4 X Lw W sm sn m n K).clr (Component.bitsBE sm m) (Component.bitsBE sn 0)
      [false] [true] (outq (m * n * K) K (valsA n K lv X) (m * n))
      (List.replicate (m * K) false) []).clr.toL from rfl, run_phaseB _ hg2 rfl,
    run_lrun fin rfl _ (length_toL _)]
  simp only [fin, seqs, lrun_seq, lrun_prim, KeyEqTM.lapply, Sto.toL, stP, Sto.clr, tS, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  exact ofList_append_nil [_, _] 55

theorem inputStore_eq (m n K N W : ℕ) (x : List ℕ) (lv : ℕ) :
    ParseSample.inputStore 57 [m, n, K, N, W] [x, [lv]] =
      ofList (s0 (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size K) K)
        (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size W) W) (x.flatMap (Component.bitsBE 1))
        (Component.bitsBE W lv)).toL := by
  rw [show (s0 (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size K) K)
        (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size W) W) (x.flatMap (Component.bitsBE 1))
        (Component.bitsBE W lv)).toL = [Component.bitsBE (Nat.size m) m, Component.bitsBE (Nat.size n) n,
        Component.bitsBE (Nat.size K) K, Component.bitsBE (Nat.size N) N, Component.bitsBE (Nat.size W) W,
        x.flatMap (Component.bitsBE 1), Component.bitsBE W lv] ++ List.replicate 50 [] from rfl, ofList_append_nil]
  funext i
  simp [Component.inputStore, Component.words, ParseSample, pt, Component.env, Size.eval, List.lookup, ofList_apply]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : ParseSample.Admissible ps xs) :
    ∃ m n K N W x lv, ps = [m, n, K, N, W] ∧ xs = [x, [lv]] ∧ x.length = N ∧ (∀ y ∈ x, y < 2) ∧
      lv < 2 ^ W := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [m, n, K, N, W], [x, ll], _, _ =>
    simp only [ParseSample, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsh
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hsh
    simp only [Component.env, Size.eval, List.lookup, List.zip_cons_cons, List.zip_nil_right] at h1 h3
    simp only [Size.eval, Component.env, List.lookup, List.zip_cons_cons, List.zip_nil_right] at h2 h4
    match ll, h3 with
    | [lv], _ =>
      refine ⟨m, n, K, N, W, x, lv, rfl, rfl, by simpa using h1, ?_, ?_⟩
      · simpa using h2
      · simpa using h4

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl

theorem obp_setup : ObP {0, 1, 2, 51} setup := by
  simp only [setup, seqs]
  refine .seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide)) (.seq ?_ ?_)))
  all_goals simp only [MatTM.tmplB, MatTM.cloop]; obp_tac

theorem obl_rest : Obl rest := by
  simp only [rest, consts, mkE, main, pad, phaseA, preA, rowBody, colBody, pass, initP, body, rotB,
    outStep, MatTM.cloop, clearP, phaseB, bBody, preB, fin, seqs, cif]
  repeat' first
    | exact Obl.prim _
    | apply Obl.seq
    | apply Obl.loop
    | apply Obl.ifBlank
    | apply Obl.ifBit
  all_goals rfl

theorem obp_rest : ObP ∅ rest := ObP.of_obl obl_rest rfl (by simp)

theorem implements :
    (toComponent (progM (relay ParseSample prog))).Implements ParseSample
      fun ps => exactTime (relay ParseSample prog) (canon ParseSample 57 ps) := by
  have hP : ∀ i ∈ ({0, 1, 2, 51} : Finset (Fin 57)), ParamOrBlank ParseSample i.val := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [ParamOrBlank, ParseSample]
  refine PortTM.implements_prog' ParseSample prog wf coinFree
    (PortTM.exactTime_seq_canon ParseSample hP obp_setup obp_rest)
    (PortTM.sameLens_seq_canon ParseSample hP obp_setup obp_rest)
    (fun _ => rfl) (by decide) fun ps xs h => ?_
  · obtain ⟨m, n, K, N, W, x, lv, rfl, rfl, hx, hx2, hlv⟩ := admissible h
    rw [inputStore_eq, run_prog _ _ _ _ _ _ _ (bitsVal_bitsBE_size m) (bitsVal_bitsBE_size n)
      (bitsVal_bitsBE_size K) (Component.length_bitsBE _ _) (Component.length_bitsBE _ _) (Component.length_bitsBE _ _)
      rfl hlv (Nat.lt_size_self m) (Nat.lt_size_self n)]
    have e : ParseSample.meaning [m, n, K, N, W] [x, [lv]] [] =
        [(parseSample m n K ((natsToBits x).take lv)).1,
          (parseSample m n K ((natsToBits x).take lv)).2] := by
      simp only [ParseSample, par, port, elem, List.getD_cons_succ, List.getD_cons_zero,
        List.headD_cons, Ops.fit_of_length hx]
    rw [e, parseSample_eq]
    funext i
    simp only [Component.outputStore0, Component.words, ParseSample, pt, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, Component.env, Size.eval, List.lookup, ofList_apply]
    rw [flatMap_bitsBE_one hx2]
    congr 2
    · simp only [outq, Nat.sub_self, List.replicate_zero, List.nil_append, List.flatMap_map]
      rfl
    · simp only [outq, Nat.sub_self, List.replicate_zero, List.nil_append, List.flatMap_map]
      rfl

/-! ### Charged time of the passes -/

/-- A loop of `L` rounds costing `c` each (`1` when `L = 0`). -/
def lp (L c : ℕ) : ℕ := if L = 0 then 1 else L * c

theorem ite_lp (l : List Bool) (c : ℕ) : (if l = [] then 1 else l.length * c) = lp l.length c := by
  cases l <;> simp [lp]

theorem le_lp (L c : ℕ) : L * c ≤ lp L c := by unfold lp; split_ifs <;> simp_all
theorem lp_le (L c : ℕ) : lp L c ≤ L * c + 1 := by unfold lp; split_ifs <;> simp_all

theorem cnt_seq' (M : ℕ) (p q : Prog 57) (t : Tape.Store 57) :
    cnt M (.seq p q) t = cnt M p t + cnt M q (run p t) := rfl

theorem cnt_body (M : ℕ) (t : Tape.Store 57) : cnt M body t = 166 * M + 256 := by
  simp only [body, seqs, cif, cnt, Prim.pad, ite_self]; ring

theorem cnt_outStep (M : ℕ) (o E A : Fin 57) (t : Tape.Store 57) :
    cnt M (outStep o E A) t = 6 * M + 10 := by
  simp only [outStep, cif, cnt, Prim.pad, ite_self]; ring

theorem cnt_initP (M : ℕ) (t : Tape.Store 57) : cnt M initP t = 32 * M + 48 := by
  simp only [initP, seqs, cnt, Prim.pad]; ring

theorem cnt_clearP (M : ℕ) (t : Tape.Store 57) : cnt M clearP t = 30 * M + 45 := by
  simp only [clearP, seqs, cnt, Prim.pad]; ring

/-- A loop whose rounds cost `g` of a quantity kept by the rounds. -/
theorem cnt_loop_inv (M : ℕ) (i : Fin 57) (body : Prog 57) (g : Tape.Store 57 → ℕ)
    (hR : ∀ t, cnt M body t = g t) (hT : ∀ t, g (tailAt i t) = g t) (hB : ∀ t, g (run body t) = g t)
    (s : Tape.Store 57) : cnt M (.loop i body) s = 1 + lp (s i).length (2 * M + 4 + g s) := by
  rw [MatTM.cnt_loop_eq M i body (fun t => g t = g s) (g s) (fun t ht => by
    simp only [roundStep]; rw [hB, hT, ht]) (fun t ht => by rw [hR, hT, ht]) s rfl, ite_lp]

/-- The charged time of a pass, from the lengths `N` of the data and `K`. -/
def Fp (M N K : ℕ) : ℕ :=
  32 * M + 48 + (1 + lp N (2 * M + 4 + (166 * M + 256))) +
    (2 * M + 3 + (1 + lp K (2 * M + 4 + (6 * M + 10)))) + (30 * M + 45)

theorem pres (p : Prog 57) (c : Fin 57) (h : p.preservesB c = true) (hc : p.CoinFree)
    (t : Tape.Store 57) : run p t c = t c :=
  run_eq_of_preserves p hc (preserves_of_preservesB h) t

theorem cnt_pass (M : ℕ) (o E : Fin 57) (t : Tape.Store 57) :
    cnt M (pass o E) t = Fp M (t 5).length (t 47).length := by
  have h8 : run initP t 8 = t 5 := by
    simp [initP, seqs, run_seq, run_prim, Prim.apply, Function.update_apply]
  have h47 : run (.loop 8 body) (run initP t) 47 = t 47 := by
    have := pres (.seq initP (.loop 8 body)) 47 rfl rfl t
    simpa [run_seq] using this
  simp only [pass, seqs, cnt_seq']
  rw [cnt_initP, cnt_loop_const M 8 body _ (R := 166 * M + 256) (fun j _ => cnt_body M _), h8,
    rotB, MatTM.cnt_cloop_eq M 54 47 _ (fun _ => True) (6 * M + 10) (fun _ _ => trivial)
      (fun _ _ => cnt_outStep M _ _ _ _) _ trivial, h47, cnt_clearP, ite_lp, ite_lp, Fp]
  ring

theorem tl (i c : Fin 57) (h : i ≠ c) (t : Tape.Store 57) : tailAt i t c = t c :=
  Function.update_of_ne (Ne.symm h) _ _

theorem cnt_colLoop (M : ℕ) (t : Tape.Store 57) :
    cnt M (.loop 53 colBody) t =
      1 + lp (t 53).length (2 * M + 4 + (Fp M (t 5).length (t 47).length + (2 * M + 3))) := by
  refine cnt_loop_inv M 53 colBody (fun t => Fp M (t 5).length (t 47).length + (2 * M + 3))
    (fun t => ?_) (fun t => ?_) (fun t => ?_) t
  · rw [colBody, cnt_seq', cnt_pass]; simp only [cnt, Prim.pad]; ring
  · simp only [tl 53 5 (by decide), tl 53 47 (by decide)]
  · simp only [pres colBody 5 rfl rfl, pres colBody 47 rfl rfl]

/-- The charged time of a row of `A`. -/
def Frow (M N K n : ℕ) : ℕ :=
  2 * M + 3 + (1 + lp n (2 * M + 4 + (Fp M N K + (2 * M + 3)))) + (2 * M + 3 + (2 * M + 3))

theorem cnt_rowBody (M : ℕ) (t : Tape.Store 57) :
    cnt M rowBody t = Frow M (t 5).length (t 47).length (t 49).length := by
  simp only [rowBody, seqs, cnt_seq']
  rw [cnt_colLoop]
  simp only [cnt, Prim.pad, run_prim, Prim.apply, Function.update_apply, Frow]
  simp; ring

theorem cnt_phaseA (M : ℕ) (t : Tape.Store 57) :
    cnt M phaseA t = 10 * M + 15 +
      (1 + lp (t 48).length (2 * M + 4 + Frow M (t 5).length (t 47).length (t 49).length)) := by
  rw [phaseA, cnt_seq', cnt_loop_inv M 52 rowBody
    (fun t => Frow M (t 5).length (t 47).length (t 49).length) (fun t => cnt_rowBody M t)
    (fun t => by simp only [tl 52 5 (by decide), tl 52 47 (by decide), tl 52 49 (by decide)])
    (fun t => by simp only [pres rowBody 5 rfl rfl, pres rowBody 47 rfl rfl, pres rowBody 49 rfl rfl])]
  simp only [preA, seqs, cnt, Prim.pad, run_seq, run_prim, Prim.apply, Function.update_apply]
  simp; ring

theorem cnt_phaseB (M : ℕ) (t : Tape.Store 57) :
    cnt M phaseB t = 10 * M + 15 +
      (1 + lp (t 48).length (2 * M + 4 + (Fp M (t 5).length (t 47).length + (2 * M + 3)))) := by
  rw [phaseB, cnt_seq', cnt_loop_inv M 52 bBody
    (fun t => Fp M (t 5).length (t 47).length + (2 * M + 3))
    (fun t => by rw [bBody, cnt_seq', cnt_pass]; simp only [cnt, Prim.pad]; ring)
    (fun t => by simp only [tl 52 5 (by decide), tl 52 47 (by decide)])
    (fun t => by simp only [pres bBody 5 rfl rfl, pres bBody 47 rfl rfl])]
  simp only [preB, seqs, cnt, Prim.pad, run_seq, run_prim, Prim.apply, Function.update_apply]
  simp; ring

theorem cnt_loop_cl' (M : ℕ) (t : Tape.Store 57) :
    cnt M (.loop 52 (cl 23)) t = 1 + lp (t 52).length (2 * M + 4 + (2 * M + 3)) :=
  cnt_loop_inv M 52 (cl 23) (fun _ => 2 * M + 3) (fun t => by simp [cnt, Prim.pad])
    (fun _ => rfl) (fun _ => rfl) t

theorem cnt_pad (M : ℕ) (t : Tape.Store 57) :
    cnt M pad t = 3 * (2 * M + 3) + 3 + lp (t 5).length (4 * M + 7) + lp (t 47).length (4 * M + 7) +
      lp (t 49).length (4 * M + 7) := by
  simp only [pad, seqs, cnt_seq', cnt_loop_cl']
  simp only [cnt, Prim.pad, run_prim, Prim.apply, Function.update_apply]
  have p5 : ∀ u, run (.loop 52 (cl 23) : Prog 57) u 5 = u 5 := pres _ 5 rfl rfl
  have p47 : ∀ u, run (.loop 52 (cl 23) : Prog 57) u 47 = u 47 := pres _ 47 rfl rfl
  have p49 : ∀ u, run (.loop 52 (cl 23) : Prog 57) u 49 = u 49 := pres _ 49 rfl rfl
  simp [p5, p47, p49, Function.update_apply]
  ring

/-- The charged time of the passes and the padding rounds. -/
def Fmain (M N K m n : ℕ) : ℕ :=
  (3 * (2 * M + 3) + 3 + lp N (4 * M + 7) + lp K (4 * M + 7) + lp n (4 * M + 7)) +
    (10 * M + 15 + (1 + lp m (2 * M + 4 + Frow M N K n))) +
    (10 * M + 15 + (1 + lp m (2 * M + 4 + (Fp M N K + (2 * M + 3)))))

theorem cnt_main (M : ℕ) (t : Tape.Store 57) :
    cnt M main t = Fmain M (t 5).length (t 47).length (t 48).length (t 49).length := by
  simp only [main, seqs, cnt_seq', cnt_pad, cnt_phaseA, cnt_phaseB, Fmain]
  simp only [run_seq, pres pad 5 rfl rfl, pres pad 47 rfl rfl, pres pad 48 rfl rfl,
    pres pad 49 rfl rfl, pres phaseA 5 rfl rfl, pres phaseA 47 rfl rfl, pres phaseA 48 rfl rfl,
    pres phaseA 49 rfl rfl]
  ring

theorem Fmain_ge (M N K m n : ℕ) :
    2 * M * ((m * n + m + 1) * (N + K + 1) + n) ≤ Fmain M N K m n := by
  have h1 : 2 * M * (N + K + 1) ≤ Fp M N K := by
    unfold Fp
    have := le_lp N (2 * M + 4 + (166 * M + 256)); have := le_lp K (2 * M + 4 + (6 * M + 10))
    nlinarith
  have h2 : n * Fp M N K ≤ Frow M N K n := by
    unfold Frow
    have := le_lp n (2 * M + 4 + (Fp M N K + (2 * M + 3)))
    nlinarith
  have h3 : m * Frow M N K n ≤ lp m (2 * M + 4 + Frow M N K n) :=
    (Nat.mul_le_mul_left m (by omega)).trans (le_lp _ _)
  have h4 : m * Fp M N K ≤ lp m (2 * M + 4 + (Fp M N K + (2 * M + 3))) :=
    (Nat.mul_le_mul_left m (by omega)).trans (le_lp _ _)
  have h5 : m * (n * (2 * M * (N + K + 1))) ≤ m * (n * Fp M N K) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
  have h6 : m * (n * Fp M N K) ≤ m * Frow M N K n := Nat.mul_le_mul_left _ h2
  have h7 : m * (2 * M * (N + K + 1)) ≤ m * Fp M N K := Nat.mul_le_mul_left _ h1
  have h8 := le_lp N (4 * M + 7); have h9 := le_lp K (4 * M + 7); have h10 := le_lp n (4 * M + 7)
  unfold Fmain
  nlinarith

theorem Fmain_le (M N K m n : ℕ) :
    Fmain M N K m n ≤ 2000 * ((m * n + m + 1) * (N + K + 1) + n) * (M + 1) := by
  have h1 : Fp M N K ≤ 300 * ((N + K + 1) * (M + 1)) := by
    unfold Fp
    have := lp_le N (2 * M + 4 + (166 * M + 256)); have := lp_le K (2 * M + 4 + (6 * M + 10))
    nlinarith
  have h2 : Frow M N K n ≤ 400 * ((n + 1) * ((N + K + 1) * (M + 1))) := by
    unfold Frow
    have := lp_le n (2 * M + 4 + (Fp M N K + (2 * M + 3)))
    have := Nat.mul_le_mul_left n h1
    have := Nat.zero_le (n * N * M); have := Nat.zero_le (n * K * M); have := Nat.zero_le (n * M)
    have := Nat.zero_le (n * N); have := Nat.zero_le (n * K); have := Nat.zero_le (N * M)
    have := Nat.zero_le (K * M)
    nlinarith
  have h3 := lp_le m (2 * M + 4 + Frow M N K n)
  have h4 := lp_le m (2 * M + 4 + (Fp M N K + (2 * M + 3)))
  have h5 := Nat.mul_le_mul_left m h2
  have h6 := Nat.mul_le_mul_left m h1
  have h8 := lp_le N (4 * M + 7); have h9 := lp_le K (4 * M + 7); have h10 := lp_le n (4 * M + 7)
  have := Nat.zero_le (M)
  have := Nat.zero_le (N)
  have := Nat.zero_le (N * M)
  have := Nat.zero_le (K)
  have := Nat.zero_le (K * M)
  have := Nat.zero_le (n)
  have := Nat.zero_le (n * M)
  have := Nat.zero_le (n * N)
  have := Nat.zero_le (n * N * M)
  have := Nat.zero_le (n * K)
  have := Nat.zero_le (n * K * M)
  have := Nat.zero_le (m)
  have := Nat.zero_le (m * M)
  have := Nat.zero_le (m * N)
  have := Nat.zero_le (m * N * M)
  have := Nat.zero_le (m * K)
  have := Nat.zero_le (m * K * M)
  have := Nat.zero_le (m * n)
  have := Nat.zero_le (m * n * M)
  have := Nat.zero_le (m * n * N)
  have := Nat.zero_le (m * n * N * M)
  have := Nat.zero_le (m * n * K)
  have := Nat.zero_le (m * n * K * M)
  unfold Fmain
  nlinarith

/-! ### Time of the setup -/

theorem et_unaryB (L : List (List Bool)) (hL : L.length = 57) (src dst : Fin 57)
    (h1 : src ≠ 51) (h2 : src ≠ 52) (h3 : src ≠ dst) (h4 : src ≠ 53) (h6 : (51 : Fin 57) ≠ dst)
    (h8 : (52 : Fin 57) ≠ dst) (h10 : dst ≠ 53) (h51 : L.getD 51 [] = []) (h52 : L.getD 52 [] = [])
    (h53 : L.getD 53 [] = []) (hd : L.getD dst [] = []) {M : ℕ} (hM : ∀ x ∈ L, x.length ≤ M)
    (hv : bitsVal (L.getD src []) ≤ M) :
    exactTime (unaryB src 51 52 dst 53) (ofList L) ≤
      20 * ((L.getD src []).length + bitsVal (L.getD src []) + 1) * (M + 1) :=
  (exactTime_le_cnt _ _ (maxLe_unaryB h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 _
    h51 h52 hd h53 (maxLen_ofList_le hM) hv)).trans
    (cnt_unaryB_le h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 _ h51 h52 hd h53 M)

theorem et_tmplB (L : List (List Bool)) (hL : L.length = 57) (X Y U : Fin 57)
    (h2 : (52 : Fin 57) ≠ Y) (h3 : (52 : Fin 57) ≠ U) (h4 : (53 : Fin 57) ≠ U) (h5 : Y ≠ U)
    (h6 : (53 : Fin 57) ≠ Y) (h53 : L.getD 53 [] = []) {M : ℕ} (hM : ∀ x ∈ L, x.length ≤ M)
    (hU : (L.getD U []).length + (L.getD X []).length * (L.getD Y []).length ≤ M) :
    exactTime (MatTM.tmplB 52 53 X Y U) (ofList L) ≤
      (4 * M + 9) * (1 + 2 * (L.getD X []).length + (L.getD X []).length * (L.getD Y []).length) :=
  (exactTime_le_cnt _ _ (MatTM.maxLe_tmplB (by decide) h2 h3 h4 h5 _ h53 (maxLen_ofList_le hM)
    hU)).trans (MatTM.cnt_tmplB_le h2 h5 h6 M _)

theorem mem_set_le {L : List (List Bool)} {M : ℕ} (hM : ∀ x ∈ L, x.length ≤ M) (i : ℕ)
    {v : List Bool} (hv : v.length ≤ M) : ∀ x ∈ L.set i v, x.length ≤ M := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h | h
  · exact hM x h
  · rw [h]; exact hv

theorem et_setup (A0 A1 A2 A3 A4 X Lw : List Bool) {m n K S : ℕ} (hm : bitsVal A0 = m)
    (hn : bitsVal A1 = n) (hK : bitsVal A2 = K)
    (h0 : ∀ x ∈ (s0 A0 A1 A2 A3 A4 X Lw).toL, x.length ≤ S) (hmS : m ≤ S) (hnS : n ≤ S)
    (hKS : K ≤ S) (hmK : m * K ≤ S) (hnmK : n * (m * K) ≤ S) :
    exactTime setup (ofList (s0 A0 A1 A2 A3 A4 X Lw).toL) ≤
      20 * (A2.length + K + 1) * (S + 1) + 20 * (A0.length + m + 1) * (S + 1) +
        20 * (A1.length + n + 1) * (S + 1) + (4 * S + 9) * (1 + 2 * m + m * K) +
        (4 * S + 9) * (1 + 2 * n + n * (m * K)) := by
  set L0 := (s0 A0 A1 A2 A3 A4 X Lw).toL with hL0
  set L1 := L0.set 47 (List.replicate K true)
  set L2 := L1.set 48 (List.replicate m true)
  set L3 := L2.set 49 (List.replicate n true)
  set L4 := L3.set 50 (List.replicate (m * K) false)
  have r1 : run (unaryB (k := 57) 2 51 52 47 53) (ofList L0) = ofList L1 := by
    rw [run_unaryB' _ rfl 2 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl]
    show ofList (L0.set 47 (List.replicate (bitsVal A2) true)) = _; rw [hK]
  have r2 : run (unaryB (k := 57) 0 51 52 48 53) (ofList L1) = ofList L2 := by
    rw [run_unaryB' _ (by simp [L1, L0, Sto.toL]) 0 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl]
    show ofList (L1.set 48 (List.replicate (bitsVal A0) true)) = _; rw [hm]
  have r3 : run (unaryB (k := 57) 1 51 52 49 53) (ofList L2) = ofList L3 := by
    rw [run_unaryB' _ (by simp [L2, L1, L0, Sto.toL]) 1 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl]
    show ofList (L2.set 49 (List.replicate (bitsVal A1) true)) = _; rw [hn]
  have r4 : run (MatTM.tmplB (k := 57) 52 53 48 47 50) (ofList L3) = ofList L4 := by
    rw [run_tmplB' _ (by simp [L3, L2, L1, L0, Sto.toL]) 48 47 50 (by decide) (by decide)
      (by decide) (by decide) rfl rfl]
    show ofList (L3.set 50 ([] ++ List.replicate ((List.replicate m true).length *
      (List.replicate K true).length) false)) = _
    rw [List.length_replicate, List.length_replicate, List.nil_append]
  have m1 : ∀ x ∈ L1, x.length ≤ S := mem_set_le h0 _ (by simpa using hKS)
  have m2 : ∀ x ∈ L2, x.length ≤ S := mem_set_le m1 _ (by simpa using hmS)
  have m3 : ∀ x ∈ L3, x.length ≤ S := mem_set_le m2 _ (by simpa using hnS)
  have m4 : ∀ x ∈ L4, x.length ≤ S := mem_set_le m3 _ (by simpa using hmK)
  have b1 := et_unaryB L0 rfl 2 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl h0
    (by show bitsVal A2 ≤ S; rw [hK]; exact hKS)
  have b2 := et_unaryB L1 (by simp [L1, L0, Sto.toL]) 0 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl m1
    (by show bitsVal A0 ≤ S; rw [hm]; exact hmS)
  have b3 := et_unaryB L2 (by simp [L2, L1, L0, Sto.toL]) 1 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl m2
    (by show bitsVal A1 ≤ S; rw [hn]; exact hnS)
  have b4 := et_tmplB L3 (by simp [L3, L2, L1, L0, Sto.toL]) 48 47 50 (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl m3 (by
      show ([] : List Bool).length + (List.replicate m true).length *
        (List.replicate K true).length ≤ S
      simpa using hmK)
  have b5 := et_tmplB L4 (by simp [L4, L3, L2, L1, L0, Sto.toL]) 49 50 33 (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl m4 (by
      show ([] : List Bool).length + (List.replicate n true).length *
        (List.replicate (m * K) false).length ≤ S
      simpa using hnmK)
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at b1 b2 b3 b4 b5
  rw [show L0.getD 2 [] = A2 from rfl, hK] at b1
  rw [show L1.getD 0 [] = A0 from rfl, hm] at b2
  rw [show L2.getD 1 [] = A1 from rfl, hn] at b3
  rw [show L3.getD 48 [] = List.replicate m true from rfl,
    show L3.getD 47 [] = List.replicate K true from rfl, List.length_replicate,
    List.length_replicate] at b4
  rw [show L4.getD 49 [] = List.replicate n true from rfl,
    show L4.getD 50 [] = List.replicate (m * K) false from rfl, List.length_replicate,
    List.length_replicate] at b5
  simp only [setup, seqs, exactTime_seq]
  rw [r1, r2, r3, r4]
  linarith

/-! ### Running time -/

theorem canon_eq (m n K N W : ℕ) :
    canon ParseSample 57 [m, n, K, N, W] =
      ofList (s0 (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size K) K)
        (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size W) W)
        ((List.replicate N 0).flatMap (Component.bitsBE 1)) (Component.bitsBE W 0)).toL := by
  rw [← inputStore_eq]
  simp [canon, Component.zeroInputs, ParseSample, pt, Component.env, Size.eval, List.lookup]

theorem cntU_consts (M : ℕ) : PortTM.cntU M consts = 50 * M + 77 := by
  simp only [PortTM.cntU, consts, mkE, seqs, Prim.pad]; omega

theorem cntU_fin (M : ℕ) : PortTM.cntU M fin = 114 * M + 171 := by
  simp only [PortTM.cntU, fin, seqs, Prim.pad]; omega

theorem final_upper {T Ts Tr Cc Cm Cf S X sK sm sn m n K : ℕ} (e2 : T = Ts + Tr)
    (bs : Ts ≤ 20 * (sK + K + 1) * (S + 1) + 20 * (sm + m + 1) * (S + 1) +
        20 * (sn + n + 1) * (S + 1) + (4 * S + 9) * (1 + 2 * m + m * K) +
        (4 * S + 9) * (1 + 2 * n + n * (m * K)))
    (hr : Tr ≤ Cc + (Cm + Cf)) (c1 : Cc ≤ 50 * S + 77) (c2 : Cf ≤ 114 * S + 171)
    (fm : Cm ≤ 2000 * X * (S + 1)) (hS1 : 1 ≤ S) (hX1 : 1 ≤ X) (z1 : sK ≤ K) (z2 : sm ≤ m)
    (z3 : sn ≤ n) (hKX : K + 1 ≤ X) (hmX : m ≤ X) (hnX : n ≤ X) (hmKX : m * K ≤ X)
    (hnmKX : n * (m * K) ≤ X) : T ≤ 10000 * X * S := by
  have p1 : (sK + K + 1) * (S + 1) ≤ (2 * X) * (S + 1) := Nat.mul_le_mul_right _ (by omega)
  have p2 : (sm + m + 1) * (S + 1) ≤ (3 * X) * (S + 1) := Nat.mul_le_mul_right _ (by omega)
  have p3 : (sn + n + 1) * (S + 1) ≤ (3 * X) * (S + 1) := Nat.mul_le_mul_right _ (by omega)
  have p4 : (4 * S + 9) * (1 + 2 * m + m * K) ≤ (4 * S + 9) * (4 * X) :=
    Nat.mul_le_mul_left _ (by omega)
  have p5 : (4 * S + 9) * (1 + 2 * n + n * (m * K)) ≤ (4 * S + 9) * (4 * X) :=
    Nat.mul_le_mul_left _ (by omega)
  have p6 : X ≤ X * S := Nat.le_mul_of_pos_right _ hS1
  have p7 : S ≤ X * S := Nat.le_mul_of_pos_left _ hX1
  linarith

theorem final_lower {T Tm F Lo X S N W m n K : ℕ} (hT : Tm ≤ T) (hl : F ≤ Tm)
    (hg : 2 * Lo * X ≤ F)
    (hLo : max N (max W (max (m * n * K) (max (m * K) (max m (max n (max K (max 1 0))))))) = Lo)
    (hS : N + W + m * n * K + m * K + m + n + K + 1 = S) : X * S ≤ 4 * T := by
  have h8 : S ≤ 8 * Lo := by
    rw [← hS]
    generalize m * n * K = P at hLo ⊢
    generalize m * K = Q at hLo ⊢
    omega
  have : X * S ≤ X * (8 * Lo) := Nat.mul_le_mul_left _ h8
  nlinarith

theorem steps_bounds (m n K N W : ℕ) :
    ((m * n + m + 1) * (N + K + 1) + n) * (N + W + m * n * K + m * K + m + n + K + 1) ≤
        4 * exactTime prog (canon ParseSample 57 [m, n, K, N, W]) ∧
      exactTime prog (canon ParseSample 57 [m, n, K, N, W]) ≤
        10000 * ((m * n + m + 1) * (N + K + 1) + n) * (N + W + m * n * K + m * K + m + n + K + 1) := by
  rw [canon_eq]
  have hz1 := size_le_self m; have hz2 := size_le_self n; have hz3 := size_le_self K
  have hz4 := size_le_self N; have hz5 := size_le_self W
  have hP : 1 ≤ (m * n + m + 1) * (N + K + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hP1 : N + K + 1 ≤ (m * n + m + 1) * (N + K + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hP2 : m * n + m + 1 ≤ (m * n + m + 1) * (N + K + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hP3 : m * K ≤ (m * n + m + 1) * (N + K + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hP4 : n * (m * K) ≤ (m * n + m + 1) * (N + K + 1) := by
    rw [show n * (m * K) = (m * n) * K by ring]; exact Nat.mul_le_mul (by omega) (by omega)
  have hnmK : n * (m * K) = m * n * K := by ring
  generalize hS : N + W + m * n * K + m * K + m + n + K + 1 = S
  generalize hX : (m * n + m + 1) * (N + K + 1) + n = X
  have hmS : m ≤ S := by omega
  have hnS : n ≤ S := by omega
  have hKS : K ≤ S := by omega
  have hmKS : m * K ≤ S := by omega
  have hnmKS : n * (m * K) ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  have hX1 : 1 ≤ X := by omega
  have hKX : K + 1 ≤ X := by omega
  have hmX : m ≤ X := by omega
  have hnX : n ≤ X := by omega
  have hmKX : m * K ≤ X := by omega
  have hnmKX : n * (m * K) ≤ X := by omega
  have hNS : N ≤ S := by omega
  have hWS : W ≤ S := by omega
  have hmnKS : m * n * K ≤ S := by omega
  have hX0 : ((List.replicate N 0).flatMap (Component.bitsBE 1)).length = N := by
    simp [List.length_flatMap, Component.length_bitsBE, List.sum_replicate]
  have hs0 : ∀ x ∈ (s0 (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size n) n)
      (Component.bitsBE (Nat.size K) K) (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size W) W)
      ((List.replicate N 0).flatMap (Component.bitsBE 1)) (Component.bitsBE W 0)).toL, x.length ≤ S := by
    simp only [s0, Sto.toL, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Component.length_bitsBE, hX0, List.length_nil]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hm1 : maxLen (ofList (tP (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size n) n)
      (Component.bitsBE (Nat.size K) K) (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size W) W)
      ((List.replicate N 0).flatMap (Component.bitsBE 1)) (Component.bitsBE W 0) m n K).toL : Tape.Store 57) ≤ S := by
    refine maxLen_ofList_le ?_
    simp only [tP, Sto.toL, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Component.length_bitsBE, hX0, List.length_nil, List.length_replicate]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have bs := et_setup _ _ _ _ _ _ _ (bitsVal_bitsBE_size m) (bitsVal_bitsBE_size n)
    (bitsVal_bitsBE_size K) hs0 hmS hnS hKS hmKS hnmKS
  simp only [Component.length_bitsBE] at bs
  have hrs := run_setup (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size n) n)
    (Component.bitsBE (Nat.size K) K) (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size W) W)
    ((List.replicate N 0).flatMap (Component.bitsBE 1)) (Component.bitsBE W 0)
    (bitsVal_bitsBE_size m) (bitsVal_bitsBE_size n) (bitsVal_bitsBE_size K)
  have hrc := (run_lrun consts rfl _ (length_toL _)).trans (congrArg ofList (lrun_consts
    (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size n) n)
    (Component.bitsBE (Nat.size K) K) (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size W) W)
    ((List.replicate N 0).flatMap (Component.bitsBE 1)) (Component.bitsBE W 0) m n K))
  generalize hs : (ofList (s0 (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size n) n)
    (Component.bitsBE (Nat.size K) K) (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size W) W)
    ((List.replicate N 0).flatMap (Component.bitsBE 1)) (Component.bitsBE W 0)).toL : Tape.Store 57) = s
    at hrs bs ⊢
  generalize hs1 : (ofList (tP (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size n) n)
    (Component.bitsBE (Nat.size K) K) (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size W) W)
    ((List.replicate N 0).flatMap (Component.bitsBE 1)) (Component.bitsBE W 0) m n K).toL : Tape.Store 57) = s1
    at hrs hrc hm1
  generalize ht2 : tS (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size n) n)
    (Component.bitsBE (Nat.size K) K) (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size W) W)
    ((List.replicate N 0).flatMap (Component.bitsBE 1)) (Component.bitsBE W 0) (Component.bitsBE W 0).length
    (Component.bitsBE (Nat.size m) m).length (Component.bitsBE (Nat.size n) n).length m n K = t2 at hrc
  have l5 : ((ofList t2.toL : Tape.Store 57) 5).length = N := by rw [← ht2]; exact hX0
  have l47 : ((ofList t2.toL : Tape.Store 57) 47).length = K := by
    rw [← ht2]; exact List.length_replicate
  have l48 : ((ofList t2.toL : Tape.Store 57) 48).length = m := by
    rw [← ht2]; exact List.length_replicate
  have l49 : ((ofList t2.toL : Tape.Store 57) 49).length = n := by
    rw [← ht2]; exact List.length_replicate
  have e : exactTime prog s = exactTime setup s +
      (exactTime consts s1 + (exactTime main (ofList t2.toL) +
        exactTime fin (run main (ofList t2.toL)))) := by
    simp only [prog, rest, exactTime_seq, hrs, hrc]
  constructor
  · have g := ArithTM.maxGe_of_preserves_list (p := main) rfl (ofList t2.toL)
      [5, 6, 51, 50, 48, 49, 47, 43]
      (by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact preserves_of_preservesB rfl)
    have hl := cnt_le_exactTime _ _ g
    rw [cnt_main, l5, l47, l48, l49] at hl
    have l6 : ((ofList t2.toL : Tape.Store 57) 6).length = W := by
      rw [← ht2]; exact Component.length_bitsBE _ _
    have l51 : ((ofList t2.toL : Tape.Store 57) 51).length = m * n * K := by
      rw [← ht2]; exact List.length_replicate
    have l50 : ((ofList t2.toL : Tape.Store 57) 50).length = m * K := by
      rw [← ht2]; exact List.length_replicate
    have l43 : ((ofList t2.toL : Tape.Store 57) 43).length = 1 := by rw [← ht2]; rfl
    simp only [List.foldr, l5, l6, l51, l50, l48, l49, l47, l43] at hl
    have hg := Fmain_ge (max N (max W (max (m * n * K) (max (m * K) (max m (max n (max K
        (max 1 0)))))))) N K m n
    rw [hX] at hg
    have h2 : exactTime main (ofList t2.toL) ≤ exactTime prog s := by
      rw [e]
      exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))
    exact final_lower h2 hl hg rfl hS
  · have hr := exactTime_le_cnt rest s1 (PortTM.maxLe_of_f1 hS1 rest rfl s1 hm1)
    have ec : cnt S rest s1 = cnt S consts s1 +
        (cnt S main (ofList t2.toL) + cnt S fin (run main (ofList t2.toL))) := by
      simp only [rest, cnt_seq', hrc]
    have c1 := PortTM.cnt_le_cntU S consts rfl s1
    have c2 := PortTM.cnt_le_cntU S fin rfl (run main (ofList t2.toL))
    rw [cntU_consts] at c1
    rw [cntU_fin] at c2
    rw [cnt_main, l5, l47, l48, l49] at ec
    have fm := Fmain_le S N K m n
    rw [hX] at fm
    have e2 : exactTime prog s = exactTime setup s + exactTime rest s1 := by
      simp only [prog, exactTime_seq, hrs]
    rw [ec] at hr
    exact final_upper e2 bs hr c1 c2 fm hS1 hX1 hz3 hz1 hz2 hKX hmX hnX hmKX hnmKX

end ParseSampleTM

/-- **`ParseSample` on column primitives**: one pass over the data per output element, whatever
the data; `Θ(((m n + m + 1)(N + K + 1) + n) (N + W + m n K + m K + m + n + K + 1))` steps. -/
def ParseSample.tm : Circuit.Impl ParseSample :=
  progImpl ParseSample ParseSample.shaped ParseSampleTM.prog
    (.mul (.add (.mul (.add (.add (.mul "m" "n") "m") (.const 1)) (.add (.add "N" "K") (.const 1)))
    "n") (.add (.add (.add (.add (.add (.add (.add "N" "W") (.mul (.mul "m" "n") "K")) (.mul "m" "K"))
      "m") "n") "K") (.const 1)))
    ParseSampleTM.implements rfl
    ⟨10000, by norm_num, fun ps hps => by
    match ps, hps with
    | [m, n, K, N, W], _ =>
      have h := ParseSampleTM.steps_bounds m n K N W
      have e1 : ParseSample.env [m, n, K, N, W] "m" = m := rfl
      have e2 : ParseSample.env [m, n, K, N, W] "n" = n := rfl
      have e3 : ParseSample.env [m, n, K, N, W] "K" = K := rfl
      have e4 : ParseSample.env [m, n, K, N, W] "N" = N := rfl
      have e5 : ParseSample.env [m, n, K, N, W] "W" = W := rfl
      simp only [Size.eval, e1, e2, e3, e4, e5]
      constructor <;> linarith⟩

end SigabaNeo.Lattices.PKE.Regev
