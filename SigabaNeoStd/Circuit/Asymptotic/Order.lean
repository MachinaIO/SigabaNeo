import SigabaNeoStd.Circuit.Asymptotic.Normal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What the lexicographic comparison proves

Each base dominates every fixed power of each earlier base. Thus a difference in
the powers decides the ratio of two products. A difference in the coefficients of
matching products decides the sign of the two sums after their common prefix.
All comparisons are exact, including the integer logarithms and roots.
-/

namespace SigabaNeo.Circuit.Asymptotic
open Filter

private abbrev F := ℕ → ℕ
private def Tiny (x y : F) := ∀ c : ℕ, ∀ᶠ k in atTop, c * x k < y k
private def Gap (x y : F) := ∀ d c : ℕ, ∀ᶠ k in atTop, c * x k ^ d < y k

private def L (k : ℕ) := Nat.clog 2 (k + 2)
private def squareLog (k : ℕ) := 2 ^ (L k ^ 2)
private def root (p q k : ℕ) := Nat.nthRoot q (k ^ p)
private def stretched (p q k : ℕ) := 2 ^ root p q k

private theorem L_large (n : ℕ) : ∀ᶠ k in atTop, n < L k := by
  filter_upwards [eventually_ge_atTop (2 ^ n)] with k hk
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)

private theorem unit_log : Gap (fun _ ↦ 1) L := by
  intro n c
  simpa using L_large c

/-- The offset and the ceiling together cost at most two extra bits. -/
theorem logK_pow_le {k : ℕ} (hk : 2 ≤ k) : 2 ^ Size.logK.evalK k ≤ 4 * k := by
  change 2 ^ L k ≤ 4 * k
  have h1 := Nat.le_pow_clog (by decide : 1 < 2) (k + 2)
  change k + 2 ≤ 2 ^ L k at h1
  have h0 : 0 < L k := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at h1
    omega
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < k + 2)
  change 2 ^ (L k).pred < k + 2 at hp
  have eq : 2 ^ L k = 2 ^ (L k).pred * 2 := by
    rw [← pow_succ, show (L k).pred + 1 = L k from Nat.succ_pred_eq_of_pos h0]
  omega

private theorem log_id : Gap L id := by
  intro d c
  obtain ⟨B, hB⟩ := pow_le_mul_two_pow (d + 1)
  filter_upwards [L_large (4 * c * B), eventually_ge_atTop 2] with k h hk
  have hp := logK_pow_le hk
  change 2 ^ L k ≤ 4 * k at hp
  apply Nat.lt_of_mul_lt_mul_right (a := L k)
  change c * L k ^ d * L k < k * L k
  calc
    _ = c * L k ^ (d + 1) := by ring
    _ ≤ c * (B * (4 * k)) := Nat.mul_le_mul_left _ ((hB _).trans (Nat.mul_le_mul_left _ hp))
    _ = k * (4 * c * B) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left h (by omega)

private theorem lift_pow {x y : F} (h : ∀ d c : ℕ, ∀ᶠ k in atTop, c + d * x k < y k) :
    Gap (fun k ↦ 2 ^ x k) (fun k ↦ 2 ^ y k) := by
  intro d c
  filter_upwards [h d c] with k hk
  calc
    c * (2 ^ x k) ^ d ≤ 2 ^ c * (2 ^ x k) ^ d :=
      Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (c + d * x k) := by rw [pow_add, Nat.mul_comm d _, pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) hk

private theorem id_squareLog : Gap id squareLog := by
  have h : Gap (fun k ↦ 2 ^ L k) squareLog := by
    apply lift_pow (x := L) (y := fun k ↦ L k ^ 2)
    intro d c
    filter_upwards [L_large (c + d)] with k hk
    have hm := Nat.mul_le_mul_right (L k) hk
    have hl := Nat.mul_le_mul_left c (show 1 ≤ L k by omega)
    change c + d * L k < L k ^ 2
    nlinarith
  intro d c
  filter_upwards [h d c] with k hk
  have hu : k ≤ 2 ^ L k := le_trans (by omega : k ≤ k + 2) (Nat.le_pow_clog (by decide) _)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hu d)) hk

private theorem first_root (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    Gap squareLog (stretched p q) := by
  apply lift_pow (x := fun k ↦ L k ^ 2) (y := root p q)
  intro d c
  filter_upwards [log_id (2 * q) ((c + d + 1) ^ q), L_large 0, eventually_ge_atTop 1] with k hk hl hk1
  change c + d * L k ^ 2 + 1 ≤ Nat.nthRoot q (k ^ p)
  rw [Nat.le_nthRoot_iff hq.ne']
  have u : c + d * L k ^ 2 + 1 ≤ (c + d + 1) * L k ^ 2 := by
    have := Nat.mul_le_mul_left (c + 1) (Nat.one_le_pow 2 (L k) hl)
    nlinarith
  apply (Nat.pow_le_pow_left u q).trans
  rw [mul_pow, ← pow_mul]
  exact le_trans hk.le (Nat.le_self_pow hp.ne' k)

private theorem root_gap (p q r s : ℕ) (hq : 0 < q) (hs : 0 < s) (hr : p * s < r * q) :
    Gap (stretched p q) (stretched r s) := by
  apply lift_pow (x := root p q) (y := root r s)
  intro d c
  filter_upwards [eventually_ge_atTop ((c + d + 1) ^ (s * q)), eventually_ge_atTop 1] with k hk hk1
  have ha : 1 ≤ root p q k :=
    (Nat.le_nthRoot_iff hq.ne').mpr (by rw [one_pow]; exact Nat.one_le_pow _ _ hk1)
  have hb : root p q k ^ q ≤ k ^ p := (Nat.le_nthRoot_iff hq.ne').mp le_rfl
  change c + d * root p q k + 1 ≤ Nat.nthRoot s (k ^ r)
  rw [Nat.le_nthRoot_iff hs.ne', ← Nat.pow_le_pow_iff_left hq.ne']
  have u : c + d * root p q k + 1 ≤ (c + d + 1) * root p q k := by
    have := Nat.mul_le_mul_left (c + 1) ha
    nlinarith
  calc
    _ ≤ (((c + d + 1) * root p q k) ^ s) ^ q := Nat.pow_le_pow_left (Nat.pow_le_pow_left u s) q
    _ = (c + d + 1) ^ (s * q) * (root p q k ^ q) ^ s := by
      rw [← pow_mul, mul_pow, ← pow_mul, Nat.mul_comm q s]
    _ ≤ k * (k ^ p) ^ s := Nat.mul_le_mul hk (Nat.pow_le_pow_left hb s)
    _ = k ^ (p * s + 1) := by rw [pow_succ, pow_mul, Nat.mul_comm]
    _ ≤ k ^ (r * q) := Nat.pow_le_pow_right hk1 hr
    _ = _ := pow_mul _ _ _

private theorem Gap.trans {x y z : F} (h : Gap x y) (g : Gap y z) : Gap x z := by
  intro d c
  filter_upwards [h d c, g 1 1] with k hx hy
  exact hx.trans (by simpa using hy)

private theorem Gap.pow {x y : F} (h : Gap x y) (m : ℕ) : Gap (fun k ↦ x k ^ m) y := by
  intro d c
  simpa only [pow_mul] using h (m * d) c

private theorem Gap.mul {x y z : F} (hx : Gap x z) (hy : Gap y z) :
    Gap (fun k ↦ x k * y k) z := by
  intro d c
  filter_upwards [hx (d + d) c, hy (d + d) c] with k h1 h2
  rw [mul_pow]
  rw [pow_add] at h1 h2
  rcases le_total (x k) (y k) with h | h
  · exact lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))) h2
  · exact lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))) h1

private theorem quasi_power (r : ℚ) (hr : 0 < r) :
    Gap Axis.quasi.eval (Axis.power r hr).eval :=
  first_root r.num.toNat _ (by have := Rat.num_pos.mpr hr; omega) r.den_pos

private theorem axis_gap {a b : Axis} (h : a < b) : Gap a.eval b.eval := by
  change a.position < b.position at h
  cases a <;> cases b <;> simp only [Axis.position] at h <;> try linarith
  · exact log_id
  · exact log_id.trans id_squareLog
  · exact log_id.trans (id_squareLog.trans (quasi_power _ _))
  · exact id_squareLog
  · exact id_squareLog.trans (quasi_power _ _)
  · exact quasi_power _ _
  · rename_i r hr s hs
    have hq : (r.num.toNat : ℚ) / r.den < (s.num.toNat : ℚ) / s.den := by
      rwa [Axis.fraction _ hr, Axis.fraction _ hs]
    have hp := (div_lt_div_iff₀ (by exact_mod_cast r.den_pos) (by exact_mod_cast s.den_pos)).mp hq
    exact root_gap _ _ _ _ r.den_pos s.den_pos (by exact_mod_cast hp)

private theorem unbounded (a : Axis) : Gap (fun _ ↦ 1) a.eval := by
  cases a with
  | log => exact unit_log
  | index => exact unit_log.trans log_id
  | quasi => exact (unit_log.trans log_id).trans id_squareLog
  | power r hr => exact ((unit_log.trans log_id).trans id_squareLog).trans (quasi_power r hr)

theorem Axis.eventually_pos (a : Axis) : ∀ᶠ k in atTop, 0 < a.eval k := by
  simpa using unbounded a 0 0

theorem product_pos (xs : Monomial) : ∀ᶠ k in atTop, 0 < product k xs := by
  induction xs with
  | nil => exact Eventually.of_forall fun _ ↦ Nat.one_pos
  | cons t ts ih =>
    filter_upwards [(ofLex t).1.eventually_pos, ih] with k ht hs
    exact Nat.mul_pos (Nat.pow_pos ht) hs

private theorem product_below {a : Axis} {xs : Monomial}
    (h : ∀ t ∈ xs, (ofLex t).1 < a) : Gap (fun k ↦ product k xs) a.eval := by
  induction xs with
  | nil => exact unbounded a
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    exact ((axis_gap h1).pow _).mul (ih h2)

private theorem lower_power {a : Axis} {p q : ℕ} (h : p < q) {xs ys : Monomial}
    (hx : Gap (fun k ↦ product k xs) a.eval) :
    Tiny (fun k ↦ a.eval k ^ p * product k xs) (fun k ↦ a.eval k ^ q * product k ys) := by
  intro c
  filter_upwards [hx 1 c, a.eventually_pos, product_pos ys] with k hk ha hy
  rw [pow_one] at hk
  calc
    c * (a.eval k ^ p * product k xs) = a.eval k ^ p * (c * product k xs) := mul_left_comm ..
    _ < a.eval k ^ p * a.eval k := Nat.mul_lt_mul_of_pos_left hk (Nat.pow_pos ha)
    _ ≤ a.eval k ^ q := by rw [← pow_succ]; exact Nat.pow_le_pow_right ha h
    _ ≤ _ := Nat.le_mul_of_pos_right _ hy

theorem product_lt {xs ys : Monomial} (hx : Ordered xs) (hy : Ordered ys) (h : xs < ys) :
    ∀ c : ℕ, ∀ᶠ k in atTop, c * product k xs < product k ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact (lt_irrefl _ h).elim
    | cons t ts =>
      simpa only [Tiny, pow_zero, one_mul, product, Sparse.prod] using
        (lower_power (a := (ofLex t).1) (xs := []) (ys := ts) hy.2.1
          (unbounded (ofLex t).1))
  | cons t ts ih =>
    cases ys with
    | nil => exact (List.not_lt_nil _ h).elim
    | cons u us =>
      obtain ⟨_, _, ht, hts⟩ := hx
      obtain ⟨_, hu, _, hus⟩ := hy
      rcases List.cons_lt_cons_iff.mp h with h | ⟨he, tail⟩
      · rcases Prod.Lex.lt_iff.mp h with h | ⟨ha, hd⟩
        · have hb := product_below (xs := t :: ts) (a := (ofLex u).1)
            (List.forall_mem_cons.mpr ⟨h, fun v hv ↦ (ht v hv).trans h⟩)
          simpa only [Tiny, pow_zero, one_mul, product, Sparse.prod] using
            (lower_power (ys := us) hu hb)
        · simp only [product, Sparse.prod, ← ha]
          exact lower_power hd (product_below ht)
      · subst u
        intro c
        filter_upwards [ih hts hus tail c, (ofLex t).1.eventually_pos] with k hk ha
        rw [product_cons, product_cons, mul_left_comm]
        exact Nat.mul_lt_mul_of_pos_left hk (Nat.pow_pos ha)

private theorem tail_below {a : Monomial} (ha : Ordered a) {xs : Normal} (hv : Valid xs)
    (h : ∀ t ∈ xs, (ofLex t).1 < a) :
    Tiny (fun k ↦ value k xs) (fun k ↦ product k a) := by
  induction xs with
  | nil =>
    intro c
    simpa [value, Sparse.sum] using product_pos a
  | cons t ts ih =>
    obtain ⟨hm, _, _, ht⟩ := hv
    obtain ⟨hl, hr⟩ := List.forall_mem_cons.mp h
    intro c
    filter_upwards [product_lt hm ha hl (2 * c * (ofLex t).2), ih ht hr (2 * c)] with k h1 h2
    rw [value_cons]
    linarith

/-- The first differing term decides the eventual pointwise order. -/
theorem value_lt {xs ys : Normal} (hx : Valid xs) (hy : Valid ys) (h : xs < ys) :
    ∀ᶠ k in atTop, value k xs < value k ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact (lt_irrefl _ h).elim
    | cons t ts =>
      filter_upwards [product_pos (ofLex t).1] with k hk
      exact Nat.add_pos_left (Nat.mul_pos hy.2.1 hk) _
  | cons t ts ih =>
    cases ys with
    | nil => exact (List.not_lt_nil _ h).elim
    | cons u us =>
      obtain ⟨ht, _, hb, hts⟩ := hx
      obtain ⟨hu, hc, _, hus⟩ := hy
      rcases List.cons_lt_cons_iff.mp h with h | ⟨he, tail⟩
      · have small := tail_below ht hts hb 1
        rcases Prod.Lex.lt_iff.mp h with h | ⟨ha, hd⟩
        · filter_upwards [small, product_lt ht hu h ((ofLex t).2 + 1)] with k hs hl
          have := Nat.le_mul_of_pos_left (product k (ofLex u).1) hc
          rw [value_cons, value_cons]
          linarith
        · filter_upwards [small] with k hs
          have := Nat.mul_le_mul_right (product k (ofLex t).1) hd
          rw [value_cons, value_cons, ← ha]
          linarith
      · subst u
        filter_upwards [ih hts hus tail] with k hk
        exact Nat.add_lt_add_left hk _

/-- Every lower factor in a nonconstant leading term, including the sum of
all smaller terms, fits in one additional copy of the largest base after
any fixed power. This also retains the leading multiplicity from below. -/
theorem leading_powers {a : Axis} {n c : ℕ} {xs : Monomial} {ts : Normal}
    (h : Valid (toLex (toLex (a, n) :: xs, c) :: ts)) (m : ℕ) :
    ∀ᶠ k in atTop,
      a.eval k ^ n ≤ value k (toLex (toLex (a, n) :: xs, c) :: ts) ∧
      value k (toLex (toLex (a, n) :: xs, c) :: ts) ^ m ≤ a.eval k ^ (n * m + 1) := by
  obtain ⟨ha, hc, ht, hv⟩ := h
  have hsmall := tail_below ha hv ht 1
  have hlower := product_below (a := a) (xs := xs) ha.2.2.1 m ((c + 1) ^ m)
  filter_upwards [product_pos xs, hsmall, hlower] with k hp hs hl
  change 1 * (value k ts) < a.eval k ^ n * product k xs at hs
  change 0 < c at hc
  simp only [value_cons, product_cons, ofLex_toLex]
  constructor
  · exact ((Nat.le_mul_of_pos_right _ hp).trans (Nat.le_mul_of_pos_left _ hc)).trans
      (Nat.le_add_right _ _)
  · calc
      _ ≤ ((c + 1) * (a.eval k ^ n * product k xs)) ^ m := by
        apply Nat.pow_le_pow_left
        rw [add_mul]
        exact Nat.add_le_add_left (by simpa using hs.le) _
      _ = a.eval k ^ (n * m) * ((c + 1) ^ m * product k xs ^ m) := by
        rw [mul_pow, mul_pow, pow_mul, mul_left_comm]
      _ ≤ a.eval k ^ (n * m + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ hl.le

/-- Sum the first n costs starting at any public index. -/
def cumulative (f : ℕ → ℕ) (start n : ℕ) := ∑ i ∈ Finset.range n, f (start + i)

/-- The advantage eventually exceeds every fixed margin, for any starting point. -/
def Improves (a b : ℕ → ℕ) : Prop :=
  ∀ start d : ℕ, ∀ᶠ n in atTop, cumulative a start n + d ≤ cumulative b start n

theorem improves_of_lt {a b : ℕ → ℕ} (h : ∀ᶠ k in atTop, a k < b k) : Improves a b := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  intro start d
  have grow (n : ℕ) (hn : M ≤ n) :
      cumulative a start n + n ≤ cumulative b start n + (cumulative a start M + M) := by
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      have step (z : ℕ → ℕ) :
          cumulative z start (n + 1) = cumulative z start n + z (start + n) :=
        Finset.sum_range_succ _ _
      rw [step, step]
      have := hM (start + n) (by omega)
      omega
  filter_upwards [eventually_ge_atTop (cumulative a start M + M + d)] with n hn
  have := grow n (by omega)
  omega

/-- Ties ignore exactly finite changes. A strict win gives both the eventual
pointwise inequality and an unbounded cumulative advantage. -/
def Verdict (a b : ℕ → ℕ) : Ordering → Prop
  | .lt => (∀ᶠ k in atTop, a k < b k) ∧ Improves a b
  | .eq => a =ᶠ[atTop] b
  | .gt => (∀ᶠ k in atTop, b k < a k) ∧ Improves b a

end SigabaNeo.Circuit.Asymptotic

namespace SigabaNeo.Size
open Circuit.Asymptotic Filter

/-- Compare two formulas without evaluating either at a public index. -/
def compareAsymptotic (e f : Size) : Option Ordering := do
  let xs ← e.asymptoticKey
  let ys ← f.asymptoticKey
  return if xs < ys then .lt else if ys < xs then .gt else .eq

theorem compareAsymptotic_sound {a b : ℕ → ℕ} {e f : Size} {o : Ordering}
    (ha : a =ᶠ[atTop] e.evalK) (hb : b =ᶠ[atTop] f.evalK)
    (h : e.compareAsymptotic f = some o) : Verdict a b o := by
  simp only [compareAsymptotic, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨xs, hx, ys, hy, rfl⟩ := h
  obtain ⟨vx, ex⟩ := asymptoticKey_sound hx
  obtain ⟨vy, ey⟩ := asymptoticKey_sound hy
  rcases lt_trichotomy xs ys with hl | he | hg
  · rw [ite_eq_left hl, Verdict]
    suffices s : ∀ᶠ k in atTop, a k < b k from ⟨s, improves_of_lt s⟩
    filter_upwards [ha, hb, value_lt vx vy hl] with k h1 h2 hk
    simpa only [h1, h2, ex, ey] using hk
  · rw [ite_eq_right (not_lt_of_ge he.ge), ite_eq_right (not_lt_of_ge he.le), Verdict]
    filter_upwards [ha, hb] with k h1 h2
    rw [h1, h2, ← ex, ← ey, he]
  · rw [ite_eq_right (not_lt_of_ge hg.le), ite_eq_left hg, Verdict]
    suffices s : ∀ᶠ k in atTop, b k < a k from ⟨s, improves_of_lt s⟩
    filter_upwards [ha, hb, value_lt vy vx hg] with k h1 h2 hk
    simpa only [h1, h2, ex, ey] using hk

/-- Two certificates for the same tail necessarily give the same key, even
if the proofs start at different thresholds or use different formulas. -/
theorem asymptoticKey_eq_iff {a b : ℕ → ℕ} {e f : Size} {xs ys : Normal}
    (ha : a =ᶠ[atTop] e.evalK) (hb : b =ᶠ[atTop] f.evalK)
    (hx : e.asymptoticKey = some xs) (hy : f.asymptoticKey = some ys) :
    xs = ys ↔ a =ᶠ[atTop] b := by
  obtain ⟨vx, ex⟩ := asymptoticKey_sound hx
  obtain ⟨vy, ey⟩ := asymptoticKey_sound hy
  constructor
  · intro h
    filter_upwards [ha, hb] with k h1 h2
    rw [h1, h2, ← ex, ← ey, h]
  · intro h
    have same : ∀ᶠ k in atTop, value k xs = value k ys := by
      filter_upwards [ha, hb, h] with k h1 h2 hk
      rw [ex, ey, ← h1, ← h2, hk]
    rcases lt_trichotomy xs ys with lt | eq | gt
    · obtain ⟨_, hlt, he⟩ := ((value_lt vx vy lt).and same).exists
      exact (hlt.ne he).elim
    · exact eq
    · obtain ⟨_, hgt, he⟩ := ((value_lt vy vx gt).and same).exists
      exact (hgt.ne he.symm).elim

end SigabaNeo.Size
