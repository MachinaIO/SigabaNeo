import SigabaNeo.Trusted.Fixed.Submission
import Mathlib.Tactic

/-! Exact unsigned bit selection in the standard paper language.

The only arithmetic needed for a binary digit is truncated subtraction. A local
pair binds the quotient and remainder. Repeated squaring of a function
keeps the equation for a slice logarithmic in the input width.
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

private abbrev State := ℕ × ℕ × ℕ

private def next (z : State) : State :=
  let i := z.1-1
  let d := 2^i
  let b := if d ≤ z.2.2 then 1 else 0
  (i,2*z.2.1+b,z.2.2-d*b)

private def step (Γ : Scope) : Term Γ (State → State) :=
  let z : Term ((.i, State) :: Γ) State := .ref .i (by simp)
  let i := Term.sub z.fst (.nat 1)
  let d := Term.pow (.nat 2) i
  let b := ge z.snd.snd d
  .family .i (.pair i (.pair (.add (.mul (.nat 2) z.snd.fst) b)
    (.sub z.snd.snd (.mul d b))))

private theorem eval_step (ρ : Values Γ) : (step Γ).eval ρ = next := by
  funext ⟨i,q,r⟩
  let b := (ge (.nat r) (.nat (2^(i-1)))).eval ρ
  change (i-1,2*q+b,r-2^(i-1)*b) = _
  unfold b
  rw [eval_ge]
  rfl

/-- Bind the half-length function once, then call it twice. An odd length
needs a final step. No operation is added to the paper language. -/
private def twice (Γ : Scope) (odd : Bool) : Term Γ ((State → State) → State → State) :=
  let Δ := (.j, State) :: (.i, State → State) :: Γ
  let f : Term Δ (State → State) := .ref .i (by simp [Δ])
  let x : Term Δ State := .ref .j (by simp [Δ])
  let y := Term.app f (.app f x)
  .family .i (.family .j (if odd then .app (step Δ) y else y))

private theorem eval_twice (ρ : Values Γ) (odd : Bool) (f : State → State) :
    (twice Γ odd).eval ρ f = if odd then next ∘ (f ∘ f) else f ∘ f := by
  cases odd
  · rfl
  · funext x
    change (step ((.j,State) :: (.i,State → State) :: Γ)).eval (x,f,ρ) (f (f x)) = _
    erw [eval_step]
    rfl

private def steps (Γ : Scope) (n : ℕ) : Term Γ (State → State) :=
  if h : n = 0 then .family .i (.ref .i (by simp))
  else .app (twice Γ (decide (n%2 = 1))) (steps Γ (n/2))
termination_by n
decreasing_by omega

private theorem eval_steps (ρ : Values Γ) (n : ℕ) :
    (steps Γ n).eval ρ = next^[n] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [steps]
    split
    · subst n; rfl
    rw [Term.eval,eval_twice,ih (n/2) (by omega)]
    simp only [← Function.iterate_add,decide_eq_true_eq]
    split
    · rw [← Function.iterate_succ',show (n/2+n/2).succ = n by omega]
    · rw [show n/2+n/2 = n by omega]

/-- Extract the quotient and remainder on division by `2^k` in `n` binary steps. -/
def divMod (x : Term Γ ℕ) (k n : ℕ) : Term Γ (ℕ × ℕ) :=
  .snd (.app (steps Γ n) (.pair (.nat (k+n)) (.pair (.nat 0) x)))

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

private theorem result (v k n : ℕ) (h : v < 2^(k+n)) :
    next^[n] (k+n,0,v) = (k,v / 2^k,v % 2^k) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero] at h
    rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    rfl
  | succ n ih =>
    rw [show k + (n+1) = k+1+n by omega] at h ⊢
    rw [Function.iterate_succ_apply']
    rw [ih (k+1) h,next,Nat.add_sub_cancel,pow_succ]
    exact congrArg (Prod.mk k) (half_step _ _ (by positivity))

theorem eval_divMod (x : Term Γ ℕ) (ρ : Values Γ) (k n : ℕ) (h : x.eval ρ < 2^(k+n)) :
    (divMod x k n).eval ρ = (x.eval ρ / 2^k, x.eval ρ % 2^k) := by
  rw [divMod,Term.eval,Term.eval,eval_steps,Term.eval,Term.eval,Term.eval,Term.eval,result _ _ _ h]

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
