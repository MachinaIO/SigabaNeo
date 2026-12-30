import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Log

/-!
# Resource expressions

`Size` describes an exact natural number. `Size .bound` records the growing leading
term of the base-two logarithm of a resource bound. The index prevents a real
bound with implicit slack from being installed as a circuit width or a gate count.
Both uses share the same expression family and the same public namespace.
-/

namespace SigabaNeo

/-- Interpret an expression as an integer or as a bound with a signed coefficient slack. -/
inductive Size.Kind where
  | exact
  | bound
  deriving DecidableEq, Repr

/-- A resource expression. An omitted index selects exact integer arithmetic. -/
inductive Size : (kind : Size.Kind := .exact) → Type where
  | const (n : ℕ) : Size .exact
  | kappa : Size .exact
  | var (x : String) : Size .exact
  | add (a b : Size .exact) : Size .exact
  | mul (a b : Size .exact) : Size .exact
  /-- Ceiling of the binary logarithm, zero for inputs at most one. -/
  | clog2 (a : Size .exact) : Size .exact
  | pow2 (a : Size .exact) : Size .exact
  /-- Floor of the q-th root. Index zero follows the convention of `Nat.nthRoot`. -/
  | nthRoot (q : ℕ) (a : Size .exact) : Size .exact
  /-- The leading logarithmic term is c · κ^d · (log₂ κ)^e. -/
  | exponential (c d e : ℚ) (positive : 0 < c) (growing : 0 < d ∨ d = 0 ∧ 0 < e) :
      Size .bound
  deriving Repr, BEq, DecidableEq, Hashable

namespace Size

instance : Inhabited Size := ⟨.const 0⟩

/-- Induction on integer expressions keeps the index fixed. -/
@[induction_eliminator] theorem recExact {motive : Size → Prop} (s : Size)
    (const : ∀ n, motive (.const n)) (kappa : motive .kappa)
    (var : ∀ x, motive (.var x))
    (add : ∀ a b, motive a → motive b → motive (.add a b))
    (mul : ∀ a b, motive a → motive b → motive (.mul a b))
    (clog2 : ∀ a, motive a → motive (.clog2 a))
    (pow2 : ∀ a, motive a → motive (.pow2 a))
    (nthRoot : ∀ q a, motive a → motive (.nthRoot q a)) : motive s :=
  Size.rec (motive := fun k => match k with
      | .exact => motive
      | .bound => fun _ => True)
    const kappa var add mul clog2 pow2 nthRoot (fun _ _ _ _ _ => True.intro) s

instance : OfNat Size n := ⟨.const n⟩
instance : Add Size := ⟨.add⟩
instance : Mul Size := ⟨.mul⟩
instance : Coe String Size := ⟨.var⟩

/-- Natural powers are ordinary products in the existing size language. -/
def pow (a : Size) : ℕ → Size
  | 0 => 1
  | 1 => a
  | n+2 => .mul (pow a (n+1)) a

instance : Pow Size ℕ := ⟨pow⟩

-- Keep structural recursion over the whole family so the kernel computes on
-- constructors. The equality argument rules out an integer value for a bound.
-- Resolve the index before numeral defaulting when the first operand is
-- a literal, for example in `Size.eval κ env 1` or `Size.eval κ env "m"`.
@[default_instance 110] instance : Fact (Kind.exact = .exact) := ⟨rfl⟩

/-- The value at `κ`, with the variables read from `env`. -/
def eval (κ : ℕ) (env : String → ℕ) : {k : Kind} → [Fact (k = .exact)] → Size k → ℕ
  | _, _, const n => n
  | _, _, kappa => κ
  | _, _, var x => env x
  | _, _, add a b => a.eval κ env + b.eval κ env
  | _, _, mul a b => a.eval κ env * b.eval κ env
  | _, _, clog2 a => Nat.clog 2 (a.eval κ env)
  | _, _, pow2 a => 2 ^ a.eval κ env
  | _, _, nthRoot q a => Nat.nthRoot q (a.eval κ env)
  | _, h, exponential .. => nomatch h.out

@[simp] theorem eval_pow (a : Size) (n κ : ℕ) (env : String → ℕ) :
    (a ^ n).eval κ env = a.eval κ env ^ n := by
  change (a.pow n).eval κ env = _
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    cases n with
    | zero => exact (pow_one _).symm
    | succ n => rw [pow, eval, ih, pow_succ _ (n+1)]

/-- The value of an expression in `κ` alone. -/
abbrev evalK {k : Kind} [Fact (k = .exact)] (e : Size k) (κ : ℕ) : ℕ := e.eval κ fun _ => 0

/-- Replace the variables for which `σ` gives an expression. -/
def subst (σ : String → Option Size) : {k : Kind} → Size k → Size k
  | _, const n => const n
  | _, kappa => kappa
  | _, var x => (σ x).getD (var x)
  | _, add a b => add (a.subst σ) (b.subst σ)
  | _, mul a b => mul (a.subst σ) (b.subst σ)
  | _, clog2 a => clog2 (a.subst σ)
  | _, pow2 a => pow2 (a.subst σ)
  | _, nthRoot q a => nthRoot q (a.subst σ)
  | _, e@(exponential ..) => e

/-- Replace the variable `x` by `v`. -/
def subst1 {k : Kind} (e : Size k) (x : String) (v : Size) : Size k :=
  e.subst fun y => if y = x then some v else none

/-- The variables, with repetitions. -/
def vars : {k : Kind} → Size k → List String
  | _, const _ | _, kappa => []
  | _, var x => [x]
  | _, add a b | _, mul a b => a.vars ++ b.vars
  | _, clog2 a | _, pow2 a | _, nthRoot _ a => a.vars
  | _, exponential .. => []

/-- Whether `x` occurs. -/
def mentions {k : Kind} (x : String) (e : Size k) : Bool := e.vars.contains x

/-- Whether `κ` occurs. -/
def mentionsKappa : {k : Kind} → Size k → Bool
  | _, kappa => true
  | _, const _ | _, var _ => false
  | _, add a b | _, mul a b => a.mentionsKappa || b.mentionsKappa
  | _, clog2 a | _, pow2 a | _, nthRoot _ a => a.mentionsKappa
  | _, exponential .. => true

/-- Whether the expression has neither `κ` nor a variable. -/
def isConst : {k : Kind} → Size k → Bool
  | _, const _ => true
  | _, kappa | _, var _ => false
  | _, add a b | _, mul a b => a.isConst && b.isConst
  | _, clog2 a | _, pow2 a | _, nthRoot _ a => a.isConst
  | _, exponential .. => false

/-- Evaluate a closed formula. Free variables must be substituted first. -/
def evalNat (e : Size) (κ : ℕ) : Option ℕ :=
  if e.vars.isEmpty then some (e.evalK κ) else none

/-- Agreement on the free variables suffices for evaluation. -/
theorem eval_congr {e : Size} {κ : ℕ} {env env' : String → ℕ}
    (h : ∀ x ∈ e.vars, env x = env' x) : e.eval κ env = e.eval κ env' := by
  induction e with
  | const _ | kappa => rfl
  | var x => exact h x (by simp [vars])
  | add a b ha hb | mul a b ha hb =>
    simp only [vars, List.forall_mem_append] at h
    simp only [eval, ha h.1, hb h.2]
  | clog2 a ha | pow2 a ha | nthRoot _ a ha =>
    simp only [eval, ha h]

/-- A successful closed evaluation is independent of the chosen environment. -/
theorem evalNat_sound {e : Size} {κ n : ℕ} (h : e.evalNat κ = some n)
    (env : String → ℕ) : e.eval κ env = n := by
  unfold evalNat at h
  split at h
  · rename_i hclosed
    apply Eq.trans _ (Option.some.inj h)
    apply eval_congr
    simp [List.isEmpty_iff.mp hclosed]
  · cases h

theorem eval_of_isConst {e : Size} (h : e.isConst) (κ κ' : ℕ) (env env' : String → ℕ) :
    e.eval κ env = e.eval κ' env' := by
  induction e with
  | const n => rfl
  | kappa | var _ => simp [isConst] at h
  | add a b iha ihb =>
    simp only [isConst, Bool.and_eq_true] at h
    simp [eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [isConst, Bool.and_eq_true] at h
    simp [eval, iha h.1, ihb h.2]
  | clog2 a ih | pow2 a ih | nthRoot _ a ih =>
    simp only [isConst] at h
    simp only [eval, ih h]

theorem nthRoot_mono (q : ℕ) {m n : ℕ} (h : m ≤ n) : Nat.nthRoot q m ≤ Nat.nthRoot q n := by
  by_cases hq : q = 0
  · simp [hq]
  exact (Nat.le_nthRoot_iff hq).mpr ((Nat.pow_nthRoot_le (.inl hq)).trans h)

end Size

end SigabaNeo
