import SigabaNeoStd.Circuit.Asymptotic.Normalize

/-!
# Sound comparison of parameterized NAND costs

The first differing order must favor one side coefficient by coefficient.
A lower-order tail is negligible compared with one copy of any factor of
that order. If two coefficients move in opposite directions, the comparison
is inconclusive. The ordering of the symbols cannot break such a tie.
-/

namespace SigabaNeo.Circuit.Asymptotic.Key

open Filter

private abbrev Term := Factor ×ₗ ℕ
private abbrev atom (t : Term) := (ofLex t).1
private abbrev coeff (t : Term) := (ofLex t).2

/-- Does the right side pay for every term on the left of order at least g?
Both lists are already sorted. -/
private def covers (g : Monomial) : Key → Key → Bool
  | [], _ => true
  | x :: _, [] => decide (Factor.order (atom x) < g)
  | x :: xs, y :: ys =>
    if Factor.order (atom x) < g then true
    else if atom x < atom y then covers g (x :: xs) ys
    else decide (atom x = atom y ∧ coeff x ≤ coeff y) && covers g xs ys

/-- Strict comparison. Equal heads cancel completely, including their rounding. -/
def less : Key → Key → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x = y then less xs ys
    else if atom x < atom y then covers (Factor.order (atom y)) (x :: xs) ys
    else decide (atom x = atom y ∧ coeff x < coeff y) && covers (Factor.order (atom y)) xs ys

/-- Rows are compared in algorithm priority order. -/
def before : List Key → List Key → Bool
  | [], [] => true
  | x :: xs, y :: ys => if x = y then before xs ys else less x y
  | _, _ => false

@[simp] theorem before_self (xs : List Key) : before xs xs = true := by
  induction xs <;> simp [before, *]

variable {p : NandParameters} {xs ys : Key} {u : Factor}

private theorem eval_cons (k : ℕ) (x : Term) (xs : Key) :
    eval p k (x :: xs) = coeff x * Factor.eval p k (atom x) + eval p k xs := rfl

private theorem below (hu : Factor.Accurate p u) (hx : Valid p xs)
    (h : ∀ x ∈ xs, Factor.order (atom x) < Factor.order u) (c : ℕ) :
    ∀ᶠ k in atTop, c * eval p k xs < Factor.eval p k u := by
  induction xs generalizing c with
  | nil => simpa [eval, Sparse.sum] using hu.pos
  | cons x xs ih =>
    obtain ⟨ht, _, _, hv⟩ := hx
    obtain ⟨hl,hr⟩ := List.forall_mem_cons.mp h
    filter_upwards [ht.smaller hu hl (2*c*coeff x), ih hv hr (2*c)] with k h1 h2
    rw [eval_cons]
    change 2*c*coeff x * Factor.eval p k (atom x) < _ at h1
    linarith

private theorem small_head {x : Term} (hu : Factor.Accurate p u) (hx : Valid p (x :: xs))
    (h : Factor.order (atom x) < Factor.order u) :
    ∀ᶠ k in atTop, eval p k (x :: xs) < eval p k ys + Factor.eval p k u := by
  have hall : ∀ z ∈ x :: xs, Factor.order (atom z) < Factor.order u := by
    refine List.forall_mem_cons.mpr ⟨h, fun z hz => ?_⟩
    rcases Prod.Lex.lt_iff.mp (hx.2.2.1 z hz) with hl | ⟨he,_⟩
    · exact lt_trans hl h
    · exact lt_of_eq_of_lt he h
  filter_upwards [below hu hx hall 1] with k hk
  rw [one_mul] at hk
  exact hk.trans_le (Nat.le_add_left _ _)

private theorem covers_sound (hu : Factor.Accurate p u) (hx : Valid p xs)
    (h : covers (Factor.order u) xs ys = true) :
    ∀ᶠ k in atTop, eval p k xs < eval p k ys + Factor.eval p k u := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simpa [eval, Sparse.sum] using hu.pos
    | cons x xs => exact small_head hu hx (of_decide_eq_true h)
  | cons y ys ih =>
    cases xs with
    | nil =>
      filter_upwards [hu.pos] with k hk
      exact Nat.add_pos_right _ hk
    | cons x xs =>
      rw [covers] at h
      split at h
      · exact small_head hu hx (by assumption)
      split at h
      · filter_upwards [ih hx h] with k hk
        rw [eval_cons k y]
        omega
      · obtain ⟨⟨he,hc⟩,hs⟩ := (show (atom x = atom y ∧ coeff x ≤ coeff y) ∧
            covers (Factor.order u) xs ys = true by simpa using h)
        filter_upwards [ih hx.2.2.2 hs] with k hk
        rw [eval_cons, eval_cons k y, he, Nat.add_assoc]
        exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hc) hk

theorem less_sound (hx : Valid p xs) (hy : Valid p ys) (h : less xs ys = true) :
    ∀ᶠ k in atTop, eval p k xs < eval p k ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      filter_upwards [hy.1.pos] with k hk
      exact Nat.add_pos_left (Nat.mul_pos hy.2.1 hk) _
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [less] at h
      split at h
      · subst y
        filter_upwards [ih hx.2.2.2 hy.2.2.2 h] with k hk
        rw [eval_cons, eval_cons k x ys]
        exact Nat.add_lt_add_left hk _
      split at h
      · filter_upwards [covers_sound hy.1 hx h] with k hk
        rw [eval_cons k y]
        have hm := Nat.le_mul_of_pos_left (Factor.eval p k (atom y)) hy.2.1
        exact hk.trans_le (by rw [Nat.add_comm]; exact Nat.add_le_add_right hm _)
      · obtain ⟨⟨he,hc⟩,hs⟩ := (show (atom x = atom y ∧ coeff x < coeff y) ∧
            covers (Factor.order (atom y)) xs ys = true by simpa using h)
        filter_upwards [covers_sound hy.1 hx.2.2.2 hs] with k hk
        rw [eval_cons, eval_cons k y, he]
        have hm := Nat.mul_le_mul_right (Factor.eval p k (atom y)) (Nat.succ_le_of_lt hc)
        rw [Nat.succ_mul] at hm
        change eval p k xs < eval p k ys + Factor.eval p k (atom y) at hk
        omega

def compare? (xs ys : Key) : Option Ordering :=
  if xs = ys then some .eq
  else if less xs ys then some .lt
  else if less ys xs then some .gt
  else none

theorem compare_sound {a b : ℕ → ℕ} {e f : Size} {o : Ordering}
    (ha : ∀ᶠ k in atTop, a k = e.eval k (p.value k))
    (hb : ∀ᶠ k in atTop, b k = f.eval k (p.value k))
    (he : normalize p.rates e = some xs) (hf : normalize p.rates f = some ys)
    (h : compare? xs ys = some o) : Verdict a b o := by
  obtain ⟨vx,ex⟩ := normalize_sound he
  obtain ⟨vy,ey⟩ := normalize_sound hf
  unfold compare? at h
  split at h
  · subst ys
    cases h
    filter_upwards [ha,hb] with k hk hl
    rw [hk, hl, ← ex, ← ey]
  split at h
  · next hlt =>
      cases h
      suffices hs : ∀ᶠ k in atTop, a k < b k from ⟨hs, improves_of_lt hs⟩
      filter_upwards [ha, hb, less_sound vx vy hlt] with k hk hl hu
      rw [hk, hl, ← ex, ← ey]
      exact hu
  split at h
  · next hgt =>
      cases h
      suffices hs : ∀ᶠ k in atTop, b k < a k from ⟨hs, improves_of_lt hs⟩
      filter_upwards [ha, hb, less_sound vy vx hgt] with k hk hl hu
      rw [hk, hl, ← ex, ← ey]
      exact hu
  contradiction

end SigabaNeo.Circuit.Asymptotic.Key
