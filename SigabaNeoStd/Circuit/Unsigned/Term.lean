import SigabaNeo.Trusted.Fixed.Submission
import Mathlib.Tactic

/-! Exact unsigned bit selection in the standard paper language.

The only arithmetic needed for a binary digit is truncated subtraction. A local
pair binds the previously computed quotient and remainder once per digit.
-/
namespace SigabaNeo.Fixed.Unsigned
open Paper

namespace Formula

variable {Γ : Scope}

def ge (x y : Term Γ ℕ) : Term Γ ℕ := .sub (.nat 1) (.sub y x)

theorem eval_ge (x y : Term Γ ℕ) (ρ : Values Γ) :
    (ge x y).eval ρ = if y.eval ρ ≤ x.eval ρ then 1 else 0 := by
  simp only [ge, Term.eval]
  split <;> omega

private def step (Γ : Scope) (d : ℕ) : Term Γ ((ℕ × ℕ) → ℕ × ℕ) :=
  let z : Term ((.i, ℕ × ℕ) :: Γ) (ℕ × ℕ) := .ref .i (by simp)
  let b := ge (.snd z) (.nat d)
  .family .i (.pair (.add (.mul (.nat 2) (.fst z)) b)
    (.sub (.snd z) (.mul (.nat d) b)))

private theorem eval_step (d : ℕ) (ρ : Values Γ) (q r : ℕ) :
    (step Γ d).eval ρ (q, r) =
      (2 * q + (if d ≤ r then 1 else 0), r - d * (if d ≤ r then 1 else 0)) := by
  change (2 * q + (ge (.nat r) (.nat d)).eval ρ,
    r - d * (ge (.nat r) (.nat d)).eval ρ) = _
  rw [eval_ge]
  rfl

/-- Extract the quotient and remainder on division by `2^k` in `n` binary steps. -/
def divMod (x : Term Γ ℕ) (k : ℕ) : ℕ → Term Γ (ℕ × ℕ)
  | 0 => .pair (.nat 0) x
  | n+1 => .app (step Γ (2^k)) (divMod x (k+1) n)

theorem half_step (x d : ℕ) (hd : 0 < d) :
    (2 * (x / (d * 2)) + (if d ≤ x % (d * 2) then 1 else 0),
      x % (d * 2) - d * (if d ≤ x % (d * 2) then 1 else 0)) = (x / d, x % d) := by
  have hb := Nat.mod_lt x (show 0 < d * 2 by omega)
  have hq := Nat.mod_mul_right_div_self x d 2
  have he := Nat.mod_add_div (x % (d * 2)) d
  rw [Nat.mod_mod_of_dvd x (dvd_mul_right d 2)] at he
  rw [← Nat.div_div_eq_div_mul]
  by_cases h : d ≤ x % (d * 2)
  · have hd1 : x % (d * 2) / d = 1 :=
      Nat.div_eq_of_lt_le (by simpa using h) (by simpa [Nat.mul_comm] using hb)
    rw [hd1] at hq he
    simp only [h, ↓reduceIte, mul_one, Prod.mk.injEq] at *
    omega
  · have hd0 := Nat.div_eq_of_lt (Nat.lt_of_not_le h)
    rw [hd0] at hq he
    simp only [h, ↓reduceIte, mul_zero, Prod.mk.injEq] at *
    omega

theorem eval_divMod (x : Term Γ ℕ) (ρ : Values Γ) (k n : ℕ) (h : x.eval ρ < 2^(k+n)) :
    (divMod x k n).eval ρ = (x.eval ρ / 2^k, x.eval ρ % 2^k) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero] at h
    rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    rfl
  | succ n ih =>
    rw [divMod, Term.eval, ih (k+1) (by rwa [show k + 1 + n = k + (n + 1) by omega])]
    rw [eval_step, pow_succ]
    exact half_step _ _ (by positivity)

def slice (w off len : ℕ) (x : Term Γ ℕ) : Term Γ ℕ :=
  let q := if off = 0 then x else .fst (divMod x off (w - off))
  if w ≤ off + len then q else .snd (divMod q len (w - (off + len)))

theorem eval_slice (w off len : ℕ) (x : Term Γ ℕ) (ρ : Values Γ) (h : x.eval ρ < 2^w) :
    (slice w off len x).eval ρ = x.eval ρ / 2^off % 2^len := by
  have hx : x.eval ρ < 2^(off+(w-off)) :=
    h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hq : x.eval ρ / 2^off < 2^(len + (w - (off + len))) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let q := if off = 0 then x else Term.fst (divMod x off (w - off))
  have he : q.eval ρ = x.eval ρ / 2^off := by
    unfold q
    split
    · subst off; simp
    · rw [Term.eval, eval_divMod _ _ _ _ hx]
  change (if w ≤ off + len then q else Term.snd (divMod q len (w - (off + len)))).eval ρ = _
  split
  · rw [Nat.sub_eq_zero_of_le ‹_›,Nat.add_zero] at hq
    rw [Nat.mod_eq_of_lt hq,he]
  · rw [Term.eval, eval_divMod _ _ _ _ (by rwa [he]), he]

end Formula
end SigabaNeo.Fixed.Unsigned
