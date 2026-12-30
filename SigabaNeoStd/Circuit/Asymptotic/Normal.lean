import SigabaNeo.Trusted.Circuit.Size
import Mathlib.Data.List.Lex
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring

/-!
# Exact normal forms for comparing circuit sizes

The input language is `Size`. Internally we use the same descending sparse list twice.
In a product its entries are bases with their exponents. In a sum they are products
with their coefficients. Both orders are the ordinary lexicographic order on lists.
This file proves exact evaluation, including all rounding, for every accepted expression.
-/

namespace SigabaNeo.Circuit

/-- The logarithm used in the exact comparison fragment. -/
def _root_.SigabaNeo.Size.logK : Size := .clog2 (.kappa + 2)

namespace Asymptotic

/-- Bases in increasing order. A rational exponent always applies inside the floor. -/
inductive Axis where
  | log
  | index
  | quasi
  | power (r : ℚ) (hr : 0 < r)
  deriving DecidableEq, Repr

namespace Axis

/-- Negative positions reserve the first two places, followed by the log-square
exponential and then all positive rational powers in the exponent. -/
def position : Axis → ℚ
  | log => -2
  | index => -1
  | quasi => 0
  | power r _ => r

instance : LinearOrder Axis := LinearOrder.lift' position (by
  intro a b h
  cases a <;> cases b <;> simp [position] at h ⊢ <;> linarith)

def eval : Axis → ℕ → ℕ
  | log => Size.logK.evalK
  | index => id
  | quasi => fun k ↦ 2 ^ (Size.logK.evalK k ^ 2)
  | power r _ => fun k ↦ 2 ^ Nat.nthRoot r.den (k ^ r.num.toNat)

theorem fraction (r : ℚ) (hr : 0 < r) : (r.num.toNat : ℚ) / r.den = r := by
  have he : (r.num.toNat : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hr).le
  rw [he, Rat.num_div_den]

/-- Reducing a fraction inside the floor preserves the exact integer root. -/
theorem eval_power {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    (power ((p : ℚ) / q) (by positivity)).eval k = 2 ^ Nat.nthRoot q (k ^ p) := by
  let r := (p : ℚ) / q
  have hr : 0 < r := by unfold r; positivity
  have eq : r.num.toNat * q = p * r.den := by
    have he := (div_eq_div_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)
      (by positivity : (q : ℚ) ≠ 0)).mp (fraction r hr : _ = (p : ℚ) / q)
    exact_mod_cast he
  suffices ∀ x, x ≤ Nat.nthRoot r.den (k ^ r.num.toNat) ↔ x ≤ Nat.nthRoot q (k ^ p) from
    congrArg (fun t : ℕ ↦ 2 ^ t) (le_antisymm ((this _).mp le_rfl) ((this _).mpr le_rfl))
  intro x
  rw [Nat.le_nthRoot_iff r.den_ne_zero, Nat.le_nthRoot_iff hq.ne',
    ← Nat.pow_le_pow_iff_left hq.ne', ← Nat.pow_le_pow_iff_left (a := x ^ q) r.den_ne_zero,
    ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, eq, Nat.mul_comm r.den q]

end Axis

abbrev Sparse (α : Type) := List (α ×ₗ ℕ)
abbrev Monomial := Sparse Axis
abbrev Normal := Sparse Monomial

variable {α : Type} [LinearOrder α]

def Good (P : α → Prop) : Sparse α → Prop
  | [] => True
  | t :: ts => P (ofLex t).1 ∧ 0 < (ofLex t).2 ∧
      (∀ u ∈ ts, (ofLex u).1 < (ofLex t).1) ∧ Good P ts

abbrev Ordered : Monomial → Prop := Good (fun _ ↦ True)
abbrev Valid : Normal → Prop := Good Ordered

def put (a : α) (c : ℕ) : Sparse α → Sparse α
  | [] => [toLex (a, c)]
  | t :: ts =>
    if a < (ofLex t).1 then t :: put a c ts
    else if a = (ofLex t).1 then toLex (a, c + (ofLex t).2) :: ts
    else toLex (a, c) :: t :: ts

def merge : Sparse α → Sparse α → Sparse α
  | [], ys => ys
  | t :: ts, ys => put (ofLex t).1 (ofLex t).2 (merge ts ys)

private theorem below_put {a b : α} {c : ℕ} {ts : Sparse α} (h : a < b)
    (hs : ∀ t ∈ ts, (ofLex t).1 < b) :
    ∀ t ∈ put a c ts, (ofLex t).1 < b := by
  induction ts with
  | nil => simpa [put] using h
  | cons t ts ih =>
    simp only [List.forall_mem_cons] at hs
    rw [put]
    split_ifs <;> simp only [List.forall_mem_cons, ofLex_toLex]
    · exact ⟨hs.1, ih hs.2⟩
    · exact ⟨h, hs.2⟩
    · exact ⟨h, hs⟩

theorem Good.put {P : α → Prop} {a : α} {c : ℕ} {ts : Sparse α}
    (hs : Good P ts) (ha : P a) (hc : 0 < c) : Good P (put a c ts) := by
  induction ts with
  | nil => exact ⟨ha, hc, by simp, trivial⟩
  | cons t ts ih =>
    obtain ⟨ht, hd, hb, hv⟩ := hs
    rw [Asymptotic.put]
    split
    · exact ⟨ht, hd, below_put (by assumption) hb, ih hv⟩
    split
    · subst a
      exact ⟨ha, Nat.add_pos_left hc _, hb, hv⟩
    · have hl : (ofLex t).1 < a := lt_of_le_of_ne (le_of_not_gt (by assumption))
        (Ne.symm (by assumption))
      refine ⟨ha, hc, ?_, ht, hd, hb, hv⟩
      exact List.forall_mem_cons.mpr ⟨hl, fun u hu ↦ (hb u hu).trans hl⟩

theorem Good.merge {P : α → Prop} {xs ys : Sparse α} (hx : Good P xs) (hy : Good P ys) :
    Good P (merge xs ys) := by
  induction xs with
  | nil => exact hy
  | cons t ts ih =>
    obtain ⟨ha, hc, _, hv⟩ := hx
    exact (ih hv).put ha hc

namespace Sparse

/-- Sparse products and sums share the same insertion and collection routines.
Parameter powers and ordinary asymptotic axes use different evaluators. -/
def prod (f : α → ℕ) : Sparse α → ℕ
  | [] => 1
  | t :: ts => f (ofLex t).1 ^ (ofLex t).2 * prod f ts

def sum (f : α → ℕ) : Sparse α → ℕ
  | [] => 0
  | t :: ts => (ofLex t).2 * f (ofLex t).1 + sum f ts

private theorem prod_put (f : α → ℕ) (a : α) (c : ℕ) (xs : Sparse α) :
    prod f (put a c xs) = f a ^ c * prod f xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    rw [put]
    split_ifs with h he
    · rw [prod, prod, ih, mul_left_comm]
    · subst a
      simp only [prod, ofLex_toLex, pow_add, mul_assoc]
    · rfl

theorem prod_merge (f : α → ℕ) (xs ys : Sparse α) :
    prod f (merge xs ys) = prod f xs * prod f ys := by
  induction xs with
  | nil => simp [merge, prod]
  | cons t ts ih => rw [merge, prod_put, prod, ih, mul_assoc]

theorem sum_put (f : α → ℕ) (a : α) (c : ℕ) (xs : Sparse α) :
    sum f (put a c xs) = c * f a + sum f xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    rw [put]
    split_ifs with h he
    · rw [sum, sum, ih, add_left_comm]
    · subst a
      simp only [sum, ofLex_toLex, add_mul, add_assoc]
    · rfl

theorem sum_merge (f : α → ℕ) (xs ys : Sparse α) :
    sum f (merge xs ys) = sum f xs + sum f ys := by
  induction xs with
  | nil => simp [merge, sum]
  | cons t ts ih => rw [merge, sum_put, sum, ih, add_assoc]

variable (combine : α → α → α)

/-- Distribute a term and accumulate into an already sorted sum. -/
def distribute (x : α) (c : ℕ) : Sparse α → Sparse α → Sparse α
  | [], zs => zs
  | t :: ts, zs => put (combine x (ofLex t).1) (c * (ofLex t).2) (distribute x c ts zs)

def multiply : Sparse α → Sparse α → Sparse α
  | [], _ => []
  | t :: ts, ys => distribute combine (ofLex t).1 (ofLex t).2 ys (multiply ts ys)

variable {combine} {P : α → Prop} (closed : ∀ {x y}, P x → P y → P (combine x y))
include closed in
private theorem good_distribute {x : α} {c : ℕ} {ys zs : Sparse α}
    (hx : P x) (hc : 0 < c) (hy : Good P ys) (hz : Good P zs) :
    Good P (distribute combine x c ys zs) := by
  induction ys with
  | nil => exact hz
  | cons t ts ih =>
    obtain ⟨hm, hd, _, hv⟩ := hy
    exact (ih hv).put (closed hx hm) (Nat.mul_pos hc hd)

include closed in
theorem good_multiply {xs ys : Sparse α} (hx : Good P xs) (hy : Good P ys) :
    Good P (multiply combine xs ys) := by
  induction xs with
  | nil => exact trivial
  | cons t ts ih =>
    obtain ⟨hm, hd, _, hv⟩ := hx
    exact good_distribute closed hm hd hy (ih hv)

variable (f : α → ℕ) (correct : ∀ x y, f (combine x y) = f x * f y)
include correct in
private theorem sum_distribute (x : α) (c : ℕ) (ys zs : Sparse α) :
    sum f (distribute combine x c ys zs) = c * f x * sum f ys + sum f zs := by
  induction ys with
  | nil => simp [distribute, sum]
  | cons t ts ih =>
    rw [distribute, sum_put, correct, sum, ih]
    ring

include correct in
theorem sum_multiply (xs ys : Sparse α) :
    sum f (multiply combine xs ys) = sum f xs * sum f ys := by
  induction xs with
  | nil => simp [multiply, sum]
  | cons t ts ih => rw [multiply, sum_distribute f correct, sum, ih, add_mul]

end Sparse

abbrev product (k : ℕ) : Monomial → ℕ := Sparse.prod (fun a => a.eval k)
abbrev value (k : ℕ) : Normal → ℕ := Sparse.sum (product k)
abbrev multiply : Normal → Normal → Normal := Sparse.multiply merge

theorem product_cons (k : ℕ) (t : Axis ×ₗ ℕ) (ts : Monomial) :
    product k (t :: ts) = (ofLex t).1.eval k ^ (ofLex t).2 * product k ts := rfl

theorem value_cons (k : ℕ) (t : Monomial ×ₗ ℕ) (ts : Normal) :
    value k (t :: ts) = (ofLex t).2 * product k (ofLex t).1 + value k ts := rfl

theorem product_merge (k : ℕ) (xs ys : Monomial) :
    product k (merge xs ys) = product k xs * product k ys := Sparse.prod_merge _ _ _

theorem value_merge (k : ℕ) (xs ys : Normal) :
    value k (merge xs ys) = value k xs + value k ys := Sparse.sum_merge _ _ _

theorem valid_multiply {xs ys : Normal} (hx : Valid xs) (hy : Valid ys) :
    Valid (multiply xs ys) :=
  Sparse.good_multiply (fun a b => a.merge b) hx hy

theorem value_multiply (k : ℕ) (xs ys : Normal) :
    value k (multiply xs ys) = value k xs * value k ys :=
  Sparse.sum_multiply _ (product_merge k) xs ys

/-- Internal invariant. Neither the ordering nor the proof is supplied by the submitter. -/
private abbrev Expansion (f : ℕ → ℕ) :=
  {xs : Normal // Valid xs ∧ ∀ k, value k xs = f k}

private def transport {f g : ℕ → ℕ} (x : Expansion f) (h : ∀ k, f k = g k) : Expansion g :=
  ⟨x.val, x.property.1, fun k ↦ (x.property.2 k).trans (h k)⟩

private def number (n : ℕ) : Expansion (fun _ ↦ n) :=
  if h : 0 < n then
    ⟨[toLex ([], n)], ⟨trivial, h, by simp, trivial⟩, by simp [value, product, Sparse.sum, Sparse.prod]⟩
  else
    ⟨[], trivial, fun _ ↦ (Nat.eq_zero_of_not_pos h).symm⟩

private def factor (a : Axis) (n : ℕ) : Expansion (fun k ↦ a.eval k ^ n) :=
  if h : 0 < n then
    ⟨[toLex ([toLex (a, n)], 1)], ⟨⟨trivial, h, by simp, trivial⟩, Nat.one_pos, by simp, trivial⟩,
      by simp [value, product, Sparse.sum, Sparse.prod]⟩
  else transport (number 1) (by simp [Nat.eq_zero_of_not_pos h])

private def times {f g : ℕ → ℕ} (x : Expansion f) (y : Expansion g) :
    Expansion (fun k ↦ f k * g k) :=
  ⟨multiply x.val y.val, valid_multiply x.property.1 y.property.1, fun k ↦ by
    rw [value_multiply, x.property.2, y.property.2]⟩

/-- Recognize c * base^p regardless of the grouping of the product. -/
private def scaledPower (base : Size) :
    {idx : Size.Kind} → [Fact (idx = .exact)] → (e : Size idx) →
      Option {cp : ℕ × ℕ // ∀ k, e.evalK k = cp.1 * base.evalK k ^ cp.2}
  | _, _, .const c => some ⟨(c, 0), fun _ ↦ by simp [Size.evalK, Size.eval]⟩
  | _, _, .mul a b => do
    let x ← scaledPower base a
    let y ← scaledPower base b
    return ⟨(x.val.1 * y.val.1, x.val.2 + y.val.2), fun k ↦ by
      change a.evalK k * b.evalK k = _
      rw [x.property, y.property, pow_add, mul_mul_mul_comm]⟩
  | .exact, _, e =>
    if h : e = base then some ⟨(1, 1), fun _ ↦ by simp [h]⟩ else none
  | _, h, .exponential .. => nomatch h.out

private def rationalPower (n p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    Expansion (fun k ↦ 2 ^ (n * Nat.nthRoot q (k ^ p))) :=
  transport (factor (.power ((p : ℚ) / q) (by positivity)) n) (fun k ↦ by
    rw [Axis.eval_power hp hq, Nat.mul_comm n _, pow_mul])

private def rootPower (n q : ℕ) (e : Size) :
    Option (Expansion (fun k ↦ 2 ^ (n * Nat.nthRoot q (e.evalK k)))) := do
  let ⟨(c, p), h⟩ ← scaledPower .kappa e
  if hq : 0 < q then
    if hp : 0 < p ∧ c = 1 then
      return transport (rationalPower n p q hp.1 hq) (fun k ↦ by
        simp only [h, hp.2, one_mul, Size.evalK, Size.eval])
    else none
  else
    return transport (number (2 ^ n)) (by simp [Nat.eq_zero_of_not_pos hq])

private def exponentialProduct (n : ℕ) (e : Size) :
    Option (Expansion (fun k ↦ 2 ^ (n * e.evalK k))) := do
  if let some ⟨(c, p), h⟩ := scaledPower Size.logK e then
    if hp : p = 2 then
      return transport (factor .quasi (n * c)) (fun k ↦ by
        simp only [h, hp, Axis.eval, ← pow_mul, Nat.mul_comm _ (n * c), mul_assoc])
    else if hz : p = 0 then
      return transport (number (2 ^ (n * c))) (fun k ↦ by simp [h, hz])
    else none
  else
    let ⟨(c, p), h⟩ ← scaledPower .kappa e
    if hp : 0 < p then
      return transport (rationalPower (n * c) p 1 hp Nat.one_pos) (fun k ↦ by
        simp only [h, Nat.nthRoot_one_left, id_eq, mul_assoc, Size.evalK, Size.eval])
    else none

/-- Push additions and integer multiples through a power of two. Do not
evaluate the exponential at a sample index or move a multiplier into a root. -/
private def exponential (n : ℕ) : {idx : Size.Kind} → [Fact (idx = .exact)] → (e : Size idx) →
    Option (Expansion (fun k ↦ 2 ^ (n * e.evalK k)))
  | _, _, .const c => some (number (2 ^ (n * c)))
  | _, _, .kappa => rootPower n 1 .kappa
  | _, _, .nthRoot q a => rootPower n q a
  | _, _, .add a b => do
    let x ← exponential n a
    let y ← exponential n b
    return transport (times x y) (fun k ↦ by
      change _ = 2 ^ (n * (a.evalK k + b.evalK k))
      rw [mul_add, pow_add])
  | _, _, .mul (.const c) b => do
    let x ← exponential (n * c) b
    return transport x (fun k ↦ by simp [Size.evalK, Size.eval, mul_assoc])
  | _, _, .mul a (.const c) => do
    let x ← exponential (n * c) a
    return transport x (fun k ↦ by simp [Size.evalK, Size.eval, mul_assoc, mul_comm c])
  | _, _, .mul a b => exponentialProduct n (.mul a b)
  | _, _, _ => none

private def expand : {idx : Size.Kind} → [Fact (idx = .exact)] → (e : Size idx) → Option (Expansion e.evalK)
  | _, _, .const c => some (number c)
  | _, _, .kappa => some (transport (factor .index 1) (fun _ ↦ pow_one _))
  | _, _, .var _ => none
  | _, _, .add a b => do
    let x ← expand a
    let y ← expand b
    return ⟨merge x.val y.val, x.property.1.merge y.property.1, fun k ↦ by
      rw [value_merge, x.property.2, y.property.2]
      rfl⟩
  | _, _, .mul a b => do return times (← expand a) (← expand b)
  | _, _, .clog2 a =>
    if h : Size.clog2 a = Size.logK then
      some (transport (factor .log 1) (fun k ↦ by rw [pow_one, h]; rfl))
    else none
  | _, _, .pow2 a => do
    let x ← exponential 1 a
    return transport x (fun k ↦ by rw [one_mul]; rfl)
  | _, _, .nthRoot _ _ => none
  | _, h, .exponential .. => nomatch h.out

end Asymptotic

open Asymptotic

/-- Exact comparison key. Unsupported syntax has no score, including an unbound variable. -/
def _root_.SigabaNeo.Size.asymptoticKey (e : Size) : Option Normal := (expand e).map Subtype.val

theorem _root_.SigabaNeo.Size.asymptoticKey_sound {e : Size} {xs : Normal} (h : e.asymptoticKey = some xs) :
    Valid xs ∧ ∀ k, value k xs = e.evalK k := by
  obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact x.property

end SigabaNeo.Circuit
