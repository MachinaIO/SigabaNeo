import SigabaNeo.Trusted.Program
import Mathlib.Tactic
import Mathlib.Data.Nat.Size

/-!
# Polynomial bounds of size expressions, with a degree in the adversary's cost

The cost proof of the reduction (`PE.ExpLUT.ReductionCost`) bounds the cost expressions of the
operations of the own code at their call sites by `c · X^d · (Y + 1)^k`, where `X` is polynomial
in `κ` and `Y` is linear in the adversary's cost. Only the exponent `k` matters for the final
degree, so `c` and `d` are only shown to exist.

Every variable has a class (`Cls`):

* `k`: at most `X` (the dimensions, loop variables below a dimension);
* `lg`: `2^v` at most `X` (the bit count `b` and the loop variables below it);
* `a`: at most `Y` (the query bits `L` and the width `Wq` of lengths).

`dg cls e` is the degree of `e` in the variables of class `a` (`none` when the shape is not
recognized: `κ`, an unclassified variable, `2^x` with `x` not logarithmic). `pg cls e` is the
degree of `2^e`, for `e` built from constants, `lg` variables, `⌈log₂ ·⌉`, sums and constant
multiples. `dg_sound`, `pg_sound` prove the bounds. Both functions are computable, so the
degrees of the concrete expressions of the own code are found by `decide`.
-/

namespace AdvancedCryptography.ExpLUT.Red.Cost

open SigabaNeo (Size)
open SigabaNeo.Circuit

/-- The class of a variable. -/
inductive Cls where
  | k
  | lg
  | a
  deriving DecidableEq, Repr

mutual
/-- The degree of an expression in the variables of class `a`. -/
def dg (cls : String → Option Cls) : {idx : Size.Kind} → [Fact (idx = .exact)] → Size idx → Option ℕ
  | _, _, .const _ => some 0
  | _, _, .kappa | _, _, .nthRoot _ _ => none
  | _, _, .var x => match cls x with
    | some .k => some 0
    | some .lg => some 0
    | some .a => some 1
    | none => none
  | _, _, .add a b => match dg cls a, dg cls b with
    | some i, some j => some (max i j)
    | _, _ => none
  | _, _, .mul a b => match dg cls a, dg cls b with
    | some i, some j => some (i + j)
    | _, _ => none
  | _, _, .clog2 a => dg cls a
  | _, _, .pow2 a => pg cls a
  | _, h, .exponential .. => nomatch h.out

/-- The degree of `2^e`, for a logarithmic `e`. -/
def pg (cls : String → Option Cls) : {idx : Size.Kind} → [Fact (idx = .exact)] → Size idx → Option ℕ
  | _, _, .const _ => some 0
  | _, _, .kappa | _, _, .nthRoot _ _ => none
  | _, _, .var x => if cls x = some .lg then some 0 else none
  | _, _, .add a b => match pg cls a, pg cls b with
    | some i, some j => some (i + j)
    | _, _ => none
  | _, _, .mul (.const n) b => match pg cls b with
    | some j => some (n * j)
    | none => none
  | _, _, .mul _ _ => none
  | _, _, .clog2 a => dg cls a
  | _, _, .pow2 _ => none
  | _, h, .exponential .. => nomatch h.out
end

/-- The environment respects the classes, for the bounds `X` and `Y`. -/
def Good (cls : String → Option Cls) (X Y : ℕ) (env : String → ℕ) : Prop :=
  ∀ x, (cls x = some .k → env x ≤ X) ∧ (cls x = some .lg → 2 ^ env x ≤ X) ∧
    (cls x = some .a → env x ≤ Y)

theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_of_le_pow (Nat.lt_size_self n).le).trans (Nat.size_le.mpr Nat.lt_two_pow_self)

theorem pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < n)
    have h2 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    rw [Nat.pred_eq_sub_one] at h1
    have : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- The shape of the bounds. -/
def Bd (cls : String → Option Cls) (k : ℕ) (f : (String → ℕ) → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ X Y env, 1 ≤ X → Good cls X Y env → f env ≤ c * X ^ d * (Y + 1) ^ k

theorem one_le_XY {X Y d k : ℕ} (hX : 1 ≤ X) : 1 ≤ X ^ d * (Y + 1) ^ k :=
  Nat.mul_pos (Nat.one_le_pow _ _ hX) (Nat.one_le_pow _ _ (by omega))

theorem Bd.mono {cls : String → Option Cls} {k k' : ℕ} {f : (String → ℕ) → ℕ} (h : Bd cls k f)
    (hk : k ≤ k') : Bd cls k' f := by
  obtain ⟨c, d, h⟩ := h
  refine ⟨c, d, fun X Y env hX hG => (h X Y env hX hG).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)

theorem Bd.le {cls : String → Option Cls} {k : ℕ} {f g : (String → ℕ) → ℕ} (h : Bd cls k g)
    (hfg : ∀ env, f env ≤ g env) : Bd cls k f := by
  obtain ⟨c, d, h⟩ := h
  exact ⟨c, d, fun X Y env hX hG => (hfg env).trans (h X Y env hX hG)⟩

theorem Bd.const (cls : String → Option Cls) (k n : ℕ) : Bd cls k fun _ => n :=
  ⟨n, 0, fun X Y env hX _ => by
    have := Nat.one_le_pow k (Y + 1) (by omega)
    simp only [pow_zero, Nat.mul_one]
    exact Nat.le_mul_of_pos_right _ this⟩

theorem Bd.add {cls : String → Option Cls} {k : ℕ} {f g : (String → ℕ) → ℕ} (hf : Bd cls k f)
    (hg : Bd cls k g) : Bd cls k fun env => f env + g env := by
  obtain ⟨c, d, hf⟩ := hf
  obtain ⟨c', d', hg⟩ := hg
  refine ⟨c + c', d + d', fun X Y env hX hG => ?_⟩
  have h1 := hf X Y env hX hG
  have h2 := hg X Y env hX hG
  have p1 : X ^ d ≤ X ^ (d + d') := Nat.pow_le_pow_right hX (by omega)
  have p2 : X ^ d' ≤ X ^ (d + d') := Nat.pow_le_pow_right hX (by omega)
  have q1 : c * X ^ d * (Y + 1) ^ k ≤ c * X ^ (d + d') * (Y + 1) ^ k := by gcongr
  have q2 : c' * X ^ d' * (Y + 1) ^ k ≤ c' * X ^ (d + d') * (Y + 1) ^ k := by gcongr
  have e : (c + c') * X ^ (d + d') * (Y + 1) ^ k =
      c * X ^ (d + d') * (Y + 1) ^ k + c' * X ^ (d + d') * (Y + 1) ^ k := by ring
  show f env + g env ≤ _
  omega

theorem Bd.mul {cls : String → Option Cls} {k k' : ℕ} {f g : (String → ℕ) → ℕ}
    (hf : Bd cls k f) (hg : Bd cls k' g) : Bd cls (k + k') fun env => f env * g env := by
  obtain ⟨c, d, hf⟩ := hf
  obtain ⟨c', d', hg⟩ := hg
  refine ⟨c * c', d + d', fun X Y env hX hG => ?_⟩
  calc f env * g env ≤ (c * X ^ d * (Y + 1) ^ k) * (c' * X ^ d' * (Y + 1) ^ k') :=
        Nat.mul_le_mul (hf X Y env hX hG) (hg X Y env hX hG)
    _ = c * c' * X ^ (d + d') * (Y + 1) ^ (k + k') := by ring

theorem Bd.pow {cls : String → Option Cls} {k : ℕ} {f : (String → ℕ) → ℕ} (hf : Bd cls k f)
    (n : ℕ) : Bd cls (n * k) fun env => f env ^ n := by
  obtain ⟨c, d, hf⟩ := hf
  refine ⟨c ^ n, d * n, fun X Y env hX hG => ?_⟩
  calc f env ^ n ≤ (c * X ^ d * (Y + 1) ^ k) ^ n := Nat.pow_le_pow_left (hf X Y env hX hG) n
    _ = c ^ n * X ^ (d * n) * (Y + 1) ^ (n * k) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k n]

theorem Bd.sum {cls : String → Option Cls} {k : ℕ} {α : Type} (l : List α)
    (f : α → (String → ℕ) → ℕ) (h : ∀ a ∈ l, Bd cls k (f a)) :
    Bd cls k fun env => (l.map fun a => f a env).sum := by
  induction l with
  | nil => simpa using Bd.const cls k 0
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

/-- A bound of class `k`. -/
theorem Bd.var_k {cls : String → Option Cls} {x : String} (h : cls x = some .k) (k : ℕ) :
    Bd cls k fun env => env x :=
  ⟨1, 1, fun X Y env hX hG => by
    have h1 := (hG x).1 h
    have := Nat.one_le_pow k (Y + 1) (by omega)
    calc env x ≤ X := h1
      _ ≤ 1 * X ^ 1 * (Y + 1) ^ k := by rw [pow_one, Nat.one_mul]; exact Nat.le_mul_of_pos_right _ this⟩

mutual
theorem dg_sound (cls : String → Option Cls) (κ : ℕ) :
    ∀ (e : Size) (k : ℕ), dg cls e = some k → Bd cls k fun env => e.eval κ env
  | .const n, k, h => by
    simp only [dg, Option.some.injEq] at h; subst h
    exact Bd.const cls 0 n
  | .kappa, _, h | .nthRoot _ _, _, h => by simp [dg] at h
  | .var x, k, h => by
    simp only [dg] at h
    split at h
    · rename_i hx; simp only [Option.some.injEq] at h; subst h; exact Bd.var_k hx 0
    · rename_i hx; simp only [Option.some.injEq] at h; subst h
      refine ⟨1, 1, fun X Y env hX hG => ?_⟩
      have h1 := (hG x).2.1 hx
      have : env x < 2 ^ env x := Nat.lt_two_pow_self
      simp [Size.eval]; omega
    · rename_i hx; simp only [Option.some.injEq] at h; subst h
      refine ⟨1, 0, fun X Y env hX hG => ?_⟩
      have h1 := (hG x).2.2 hx
      simp [Size.eval]; omega
    · simp at h
  | .add a b, k, h => by
    simp only [dg] at h
    split at h
    · rename_i i j ha hb
      simp only [Option.some.injEq] at h; subst h
      exact ((dg_sound cls κ a i ha).mono (le_max_left _ _)).add
        ((dg_sound cls κ b j hb).mono (le_max_right _ _))
    · simp at h
  | .mul a b, k, h => by
    simp only [dg] at h
    split at h
    · rename_i i j ha hb
      simp only [Option.some.injEq] at h; subst h
      exact (dg_sound cls κ a i ha).mul (dg_sound cls κ b j hb)
    · simp at h
  | .clog2 a, k, h => by
    simp only [dg] at h
    exact (dg_sound cls κ a k h).le fun env => clog_le_self _
  | .pow2 a, k, h => by
    simp only [dg] at h
    exact pg_sound cls κ a k h

theorem pg_sound (cls : String → Option Cls) (κ : ℕ) :
    ∀ (e : Size) (k : ℕ), pg cls e = some k → Bd cls k fun env => 2 ^ e.eval κ env
  | .const n, k, h => by
    simp only [pg, Option.some.injEq] at h; subst h
    exact (Bd.const cls 0 (2 ^ n)).le fun _ => le_rfl
  | .kappa, _, h | .nthRoot _ _, _, h => by simp [pg] at h
  | .var x, k, h => by
    simp only [pg] at h
    split at h
    · rename_i hx; simp only [Option.some.injEq] at h; subst h
      refine ⟨1, 1, fun X Y env hX hG => ?_⟩
      have h1 := (hG x).2.1 hx
      simp [Size.eval]; omega
    · simp at h
  | .add a b, k, h => by
    simp only [pg] at h
    split at h
    · rename_i i j ha hb
      simp only [Option.some.injEq] at h; subst h
      exact ((pg_sound cls κ a i ha).mul (pg_sound cls κ b j hb)).le fun env => by
        simp [Size.eval, pow_add]
    · simp at h
  | .mul (.const n) b, k, h => by
    simp only [pg] at h
    split at h
    · rename_i j hb
      simp only [Option.some.injEq] at h; subst h
      exact ((pg_sound cls κ b j hb).pow n).le fun env => by
        simp only [Size.eval]; rw [Nat.mul_comm, pow_mul]
    · simp at h
  | .mul .kappa _, _, h | .mul (.var _) _, _, h | .mul (.add _ _) _, _, h
  | .mul (.nthRoot _ _) _, _, h
  | .mul (.mul _ _) _, _, h | .mul (.clog2 _) _, _, h | .mul (.pow2 _) _, _, h => by
    simp [pg] at h
  | .clog2 a, k, h => by
    simp only [pg] at h
    obtain ⟨c, d, hb⟩ := dg_sound cls κ a k h
    refine ⟨2 * c + 1, d, fun X Y env hX hG => ?_⟩
    have h1 := hb X Y env hX hG
    simp only at h1
    have h2 := pow_clog_le (a.eval κ env)
    have h3 := one_le_XY (d := d) (Y := Y) (k := k) hX
    simp only [Size.eval]
    calc 2 ^ Nat.clog 2 (a.eval κ env) ≤ 2 * (c * X ^ d * (Y + 1) ^ k) + 1 := by omega
      _ ≤ 2 * (c * X ^ d * (Y + 1) ^ k) + X ^ d * (Y + 1) ^ k := by omega
      _ = (2 * c + 1) * X ^ d * (Y + 1) ^ k := by ring
  | .pow2 _, _, h => by simp [pg] at h
end

/-! ### Values do not depend on unclassified variables -/

mutual
theorem dg_congr (cls : String → Option Cls) (κ κ' : ℕ) (env env' : String → ℕ)
    (he : ∀ x, cls x ≠ none → env x = env' x) :
    ∀ (e : Size) (k : ℕ), dg cls e = some k → e.eval κ env = e.eval κ' env'
  | .const _, _, _ => rfl
  | .kappa, _, h | .nthRoot _ _, _, h => by simp [dg] at h
  | .var x, _, h => by
    simp only [Size.eval]
    refine he x fun hx => ?_
    simp [dg, hx] at h
  | .add a b, k, h => by
    simp only [dg] at h
    split at h
    · rename_i i j ha hb
      simp only [Size.eval, dg_congr cls κ κ' env env' he a i ha,
        dg_congr cls κ κ' env env' he b j hb]
    · simp at h
  | .mul a b, k, h => by
    simp only [dg] at h
    split at h
    · rename_i i j ha hb
      simp only [Size.eval, dg_congr cls κ κ' env env' he a i ha,
        dg_congr cls κ κ' env env' he b j hb]
    · simp at h
  | .clog2 a, k, h => by
    simp only [dg] at h
    simp only [Size.eval, dg_congr cls κ κ' env env' he a k h]
  | .pow2 a, k, h => by
    simp only [dg] at h
    simp only [Size.eval, pg_congr cls κ κ' env env' he a k h]

theorem pg_congr (cls : String → Option Cls) (κ κ' : ℕ) (env env' : String → ℕ)
    (he : ∀ x, cls x ≠ none → env x = env' x) :
    ∀ (e : Size) (k : ℕ), pg cls e = some k → e.eval κ env = e.eval κ' env'
  | .const _, _, _ => rfl
  | .kappa, _, h | .nthRoot _ _, _, h => by simp [pg] at h
  | .var x, _, h => by
    simp only [Size.eval]
    refine he x fun hx => ?_
    simp [pg, hx] at h
  | .add a b, k, h => by
    simp only [pg] at h
    split at h
    · rename_i i j ha hb
      simp only [Size.eval, pg_congr cls κ κ' env env' he a i ha,
        pg_congr cls κ κ' env env' he b j hb]
    · simp at h
  | .mul (.const n) b, k, h => by
    simp only [pg] at h
    split at h
    · rename_i j hb
      simp only [Size.eval, pg_congr cls κ κ' env env' he b j hb]
    · simp at h
  | .mul .kappa _, _, h | .mul (.var _) _, _, h | .mul (.add _ _) _, _, h
  | .mul (.nthRoot _ _) _, _, h
  | .mul (.mul _ _) _, _, h | .mul (.clog2 _) _, _, h | .mul (.pow2 _) _, _, h => by
    simp [pg] at h
  | .clog2 a, k, h => by
    simp only [pg] at h
    simp only [Size.eval, dg_congr cls κ κ' env env' he a k h]
  | .pow2 _, _, h => by simp [pg] at h
end

/-! ### Substitution -/

/-- The environment after a substitution. -/
def substEnv (κ : ℕ) (σ : String → Option Size) (env : String → ℕ) : String → ℕ :=
  fun x => match σ x with
    | some s => s.eval κ env
    | none => env x

theorem eval_subst (κ : ℕ) (σ : String → Option Size) (env : String → ℕ) :
    ∀ e : Size, (e.subst σ).eval κ env = e.eval κ (substEnv κ σ env)
  | .const _ | .kappa => rfl
  | .var x => by
    simp only [Size.subst, Size.eval, substEnv]
    cases σ x <;> rfl
  | .add a b | .mul a b => by
    simp only [Size.subst, Size.eval, eval_subst κ σ env a, eval_subst κ σ env b]
  | .clog2 a | .pow2 a | .nthRoot _ a => by simp only [Size.subst, Size.eval, eval_subst κ σ env a]

theorem lookup_zip_map {β γ : Type} (f : β → γ) (x : String) :
    ∀ (l : List String) (m : List β),
      (l.zip (m.map f)).lookup x = ((l.zip m).lookup x).map f
  | [], _ => rfl
  | _ :: _, [] => rfl
  | y :: l, b :: m => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    split <;> simp [lookup_zip_map f x l m]

theorem lookup_zip_isSome {β : Type} (x : String) :
    ∀ (l : List String) (m : List β), l.length = m.length → x ∈ l →
      ((l.zip m).lookup x).isSome
  | [], _, _, h => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | y :: l, b :: m, hl, hx => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    split
    · rfl
    · rename_i hne
      refine lookup_zip_isSome x l m (by simpa using hl) ?_
      rcases List.mem_cons.mp hx with rfl | h
      · simp at hne
      · exact h

/-- Every variable is a parameter, and there is no `κ`. -/
def closedIn (ps : List String) : {idx : Size.Kind} → [Fact (idx = .exact)] → Size idx → Bool
  | _, _, .const _ => true
  | _, _, .kappa => false
  | _, _, .var x => ps.contains x
  | _, _, .add a b | _, _, .mul a b => closedIn ps a && closedIn ps b
  | _, _, .clog2 a | _, _, .pow2 a | _, _, .nthRoot _ a => closedIn ps a
  | _, h, .exponential .. => nomatch h.out

/-- **A parameterized expression at a call site**: substituting the arguments and evaluating is
evaluating at the parameter values, as the Component does. -/
theorem eval_substOf (κ κ' : ℕ) (component : Component) (ps : List Size) (env : String → ℕ)
    (hl : ps.length = component.params.length) :
    ∀ e : Size, closedIn component.params e = true →
      (e.subst (substOf (component.params.zip ps))).eval κ env =
        e.eval κ' (component.env (ps.map (·.eval κ env)))
  | .const _, _ => rfl
  | .kappa, h => by simp [closedIn] at h
  | .var x, h => by
    simp only [closedIn, List.contains_iff_mem] at h
    simp only [Size.subst, Size.eval, Component.env, substOf, lookup_zip_map]
    have hs := lookup_zip_isSome x component.params ps hl.symm h
    cases hq : (component.params.zip ps).lookup x with
    | none => simp [hq] at hs
    | some s => rfl
  | .add a b, h | .mul a b, h => by
    simp only [closedIn, Bool.and_eq_true] at h
    simp only [Size.subst, Size.eval, eval_substOf κ κ' component ps env hl a h.1,
      eval_substOf κ κ' component ps env hl b h.2]
  | .clog2 a, h | .pow2 a, h | .nthRoot _ a, h => by
    simp only [closedIn] at h
    simp only [Size.subst, Size.eval, eval_substOf κ κ' component ps env hl a h]

end AdvancedCryptography.ExpLUT.Red.Cost
