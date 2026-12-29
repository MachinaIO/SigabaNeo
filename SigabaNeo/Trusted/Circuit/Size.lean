import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-!
# Size expressions and asymptotic orders

Loop counts, the size parameters passed to Components, buffer lengths, element widths and indices of an
implementation circuit are written in this small language (`docs/CIRCUIT.md`). Its only variables are
the security parameter `κ`, the named sizes of a submission (each a function of `κ`), loop
variables and, inside a Component declaration, the Component's own size parameters.

* `Size`: constants, `κ`, variables, `+`, `*`, `⌈log₂ ·⌉` and `2^·`.
* `Rate`: the order `Θ(κ^d (log₂ κ)^e)`, as the pair `(d, e)`, ordered lexicographically.
* `IsTheta f r`: `f` is `Θ(κ^d (log₂ κ)^e)`, with explicit constants.
* `Size.order`: the order of an expression in `κ` alone, when the language can certify one.
  `Size.order_sound` proves it: the cost metrics of `SigabaNeo.Trusted.Circuit.Cost` are size
  expressions, and their orders are computed by this function, not declared by submissions.

The direct rules handle powers of two whose exponents are constants, ceilings of logarithms,
sums of such expressions or their constant multiples. The fallback compares pointwise lower and
upper bounds when a zero or a nested logarithm prevents direct classification. A constant zero
and a standalone `log log κ` still have no positive rate in this language.
-/

namespace SigabaNeo.Circuit

/-- Size expressions. A variable is a name: a named size, a loop variable or a Component parameter. -/
inductive Size where
  /-- `n` -/
  | const (n : ℕ)
  /-- `κ` -/
  | kappa
  /-- `x` -/
  | var (x : String)
  /-- `a + b` -/
  | add (a b : Size)
  /-- `a b` -/
  | mul (a b : Size)
  /-- `⌈log₂ a⌉` (`0` for `a ≤ 1`) -/
  | clog2 (a : Size)
  /-- `2^a` -/
  | pow2 (a : Size)
  deriving Repr, Inhabited, BEq, DecidableEq, Hashable

namespace Size

instance : OfNat Size n := ⟨.const n⟩
instance : Add Size := ⟨.add⟩
instance : Mul Size := ⟨.mul⟩
instance : Coe String Size := ⟨.var⟩

/-- The value at `κ`, with the variables read from `env`. -/
def eval (κ : ℕ) (env : String → ℕ) : Size → ℕ
  | const n => n
  | kappa => κ
  | var x => env x
  | add a b => a.eval κ env + b.eval κ env
  | mul a b => a.eval κ env * b.eval κ env
  | clog2 a => Nat.clog 2 (a.eval κ env)
  | pow2 a => 2 ^ a.eval κ env

/-- The value of an expression in `κ` alone. -/
abbrev evalK (e : Size) (κ : ℕ) : ℕ := e.eval κ fun _ => 0

/-- Replace the variables for which `σ` gives an expression. -/
def subst (σ : String → Option Size) : Size → Size
  | const n => const n
  | kappa => kappa
  | var x => (σ x).getD (var x)
  | add a b => add (a.subst σ) (b.subst σ)
  | mul a b => mul (a.subst σ) (b.subst σ)
  | clog2 a => clog2 (a.subst σ)
  | pow2 a => pow2 (a.subst σ)

/-- Replace the variable `x` by `v`. -/
def subst1 (e : Size) (x : String) (v : Size) : Size :=
  e.subst fun y => if y = x then some v else none

/-- The variables, with repetitions. -/
def vars : Size → List String
  | const _ | kappa => []
  | var x => [x]
  | add a b | mul a b => a.vars ++ b.vars
  | clog2 a | pow2 a => a.vars

/-- Whether `x` occurs. -/
def mentions (x : String) (e : Size) : Bool := e.vars.contains x

/-- Whether `κ` occurs. -/
def mentionsKappa : Size → Bool
  | kappa => true
  | const _ | var _ => false
  | add a b | mul a b => a.mentionsKappa || b.mentionsKappa
  | clog2 a | pow2 a => a.mentionsKappa

/-- Whether the expression has neither `κ` nor a variable. -/
def isConst : Size → Bool
  | const _ => true
  | kappa | var _ => false
  | add a b | mul a b => a.isConst && b.isConst
  | clog2 a | pow2 a => a.isConst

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
  | clog2 a ih => simp only [isConst] at h; simp [eval, ih h]
  | pow2 a ih => simp only [isConst] at h; simp [eval, ih h]

end Size

/-! ### Orders -/

/-- The order `Θ(κ^d (log₂ κ)^e)`. -/
structure Rate where
  d : ℕ
  e : ℕ
  deriving Repr, Inhabited, BEq, DecidableEq, Hashable

namespace Rate

instance : Zero Rate := ⟨⟨0, 0⟩⟩
instance : Add Rate := ⟨fun a b => ⟨a.d + b.d, a.e + b.e⟩⟩
instance : SMul ℕ Rate := ⟨fun c a => ⟨c * a.d, c * a.e⟩⟩

/-- Lexicographic comparison: the exponent of `κ` first. -/
def le (a b : Rate) : Prop := a.d < b.d ∨ (a.d = b.d ∧ a.e ≤ b.e)

instance (a b : Rate) : Decidable (a.le b) := by unfold le; infer_instance

/-- The larger order. -/
def max (a b : Rate) : Rate := if a.le b then b else a

/-- `κ^d (log₂ κ)^e`. -/
def fn (r : Rate) (κ : ℕ) : ℕ := κ ^ r.d * Nat.log 2 κ ^ r.e

end Rate

/-- `f` is `Θ(κ^d (log₂ κ)^e)`: from some `K` on, `f κ ≤ C κ^d (log₂ κ)^e ≤ C² f κ`. -/
def IsTheta (f : ℕ → ℕ) (r : Rate) : Prop :=
  ∃ C K : ℕ, 0 < C ∧ ∀ κ, K ≤ κ → f κ ≤ C * r.fn κ ∧ r.fn κ ≤ C * f κ

namespace Size

mutual
/-- The order of an expression in `κ` alone, when the language certifies one. -/
def directOrder (e : Size) : Option Rate :=
  if e.isConst then (if 0 < e.evalK 0 then some 0 else none) else
  match e with
  | kappa => some ⟨1, 0⟩
  | add a b => do return Rate.max (← a.directOrder) (← b.directOrder)
  | mul a b => do return (← a.directOrder) + (← b.directOrder)
  | clog2 a => do
    let r ← a.directOrder
    if 1 ≤ r.d then some ⟨0, 1⟩ else none
  | pow2 a => a.pow2Order
  | _ => none

/-- The order of `2^e`, when the language certifies one. -/
def pow2Order (e : Size) : Option Rate :=
  if e.isConst then some 0 else
  match e with
  | clog2 x => x.directOrder
  | add a b => do return (← a.pow2Order) + (← b.pow2Order)
  | mul (const c) a => do return c • (← a.pow2Order)
  | mul a (const c) => do return c • (← a.pow2Order)
  | _ => none
end

end Size

/-! ### Soundness of `Size.directOrder` -/

section Soundness

open Filter

/-- A power of `m` is eventually below `2^m`, so below a fixed multiple of it everywhere. -/
theorem pow_le_mul_two_pow (e : ℕ) : ∃ C : ℕ, ∀ m : ℕ, m ^ e ≤ C * 2 ^ m := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) e (by norm_num : (1 : ℝ) < 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N ^ e + 1, fun m => ?_⟩
  by_cases hm : N ≤ m
  · have := hN m hm
    simp only [Real.norm_eq_abs, one_mul, abs_pow, Nat.abs_cast] at this
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2)] at this
    have h' : m ^ e ≤ 2 ^ m := by exact_mod_cast this
    exact h'.trans (Nat.le_mul_of_pos_left _ (by omega))
  · have h1 : m ^ e ≤ N ^ e := Nat.pow_le_pow_left (by omega) e
    calc m ^ e ≤ (N ^ e + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.one_le_two_pow

/-- A power of `log₂ κ` is below a fixed multiple of `κ`. -/
theorem log_pow_le_mul (e : ℕ) : ∃ C : ℕ, ∀ κ : ℕ, 1 ≤ κ → Nat.log 2 κ ^ e ≤ C * κ := by
  obtain ⟨C, hC⟩ := pow_le_mul_two_pow e
  exact ⟨C, fun κ hκ => (hC _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))⟩

theorem one_le_log {κ : ℕ} (h : 2 ≤ κ) : 1 ≤ Nat.log 2 κ :=
  Nat.le_log_of_pow_le (by norm_num) (by simpa using h)

theorem one_le_fn (r : Rate) {κ : ℕ} (h : 2 ≤ κ) : 1 ≤ r.fn κ := by
  unfold Rate.fn
  have := one_le_log h
  have : 1 ≤ κ ^ r.d := Nat.one_le_pow _ _ (by omega)
  have : 1 ≤ Nat.log 2 κ ^ r.e := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- A lexicographically smaller order is dominated. -/
theorem Rate.fn_le_of_le {a b : Rate} (h : a.le b) :
    ∃ C : ℕ, 0 < C ∧ ∀ κ, 2 ≤ κ → a.fn κ ≤ C * b.fn κ := by
  rcases h with h | ⟨hd, he⟩
  · obtain ⟨C, hC⟩ := log_pow_le_mul a.e
    refine ⟨C + 1, by omega, fun κ hκ => ?_⟩
    unfold Rate.fn
    have h1 := hC κ (by omega)
    have hl : 1 ≤ Nat.log 2 κ ^ b.e := Nat.one_le_pow _ _ (one_le_log hκ)
    have hp : κ ^ a.d * κ ≤ κ ^ b.d := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) h
    calc κ ^ a.d * Nat.log 2 κ ^ a.e ≤ κ ^ a.d * ((C + 1) * κ) :=
          Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = (C + 1) * (κ ^ a.d * κ) := by ring
      _ ≤ (C + 1) * (κ ^ b.d * 1) := by rw [mul_one]; exact Nat.mul_le_mul_left _ hp
      _ ≤ (C + 1) * (κ ^ b.d * Nat.log 2 κ ^ b.e) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)
  · refine ⟨1, by omega, fun κ hκ => ?_⟩
    unfold Rate.fn
    rw [hd, one_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (one_le_log hκ) he)

namespace IsTheta

theorem const {c : ℕ} (hc : 0 < c) : IsTheta (fun _ => c) 0 :=
  ⟨c, 0, hc, fun κ _ => by simp [Rate.fn, show (0 : Rate).d = 0 from rfl,
    show (0 : Rate).e = 0 from rfl]; omega⟩

theorem kappa : IsTheta (fun κ => κ) ⟨1, 0⟩ :=
  ⟨1, 0, by omega, fun κ _ => by simp [Rate.fn]⟩

theorem congr {f g : ℕ → ℕ} {r : Rate} (h : IsTheta f r) (hfg : ∀ κ, f κ = g κ) : IsTheta g r := by
  rw [show g = f from funext fun κ => (hfg κ).symm]; exact h

theorem add {f g : ℕ → ℕ} {a b : Rate} (hf : IsTheta f a) (hg : IsTheta g b) :
    IsTheta (fun κ => f κ + g κ) (Rate.max a b) := by
  obtain ⟨C₁, K₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, K₂, hC₂, h₂⟩ := hg
  unfold Rate.max
  split_ifs with hab
  · obtain ⟨D, hD, hle⟩ := Rate.fn_le_of_le hab
    refine ⟨C₁ * D + C₂, max (max K₁ K₂) 2, by positivity, fun κ hκ => ?_⟩
    obtain ⟨u₁, l₁⟩ := h₁ κ (by omega); obtain ⟨u₂, l₂⟩ := h₂ κ (by omega)
    have := hle κ (by omega)
    show f κ + g κ ≤ _ ∧ _ ≤ _ * (f κ + g κ)
    exact ⟨by nlinarith, l₂.trans (Nat.mul_le_mul (by omega) (by omega))⟩
  · have hba : b.le a := by
      unfold Rate.le at hab ⊢; omega
    obtain ⟨D, hD, hle⟩ := Rate.fn_le_of_le hba
    refine ⟨C₁ + C₂ * D, max (max K₁ K₂) 2, by positivity, fun κ hκ => ?_⟩
    obtain ⟨u₁, l₁⟩ := h₁ κ (by omega); obtain ⟨u₂, l₂⟩ := h₂ κ (by omega)
    have := hle κ (by omega)
    show f κ + g κ ≤ _ ∧ _ ≤ _ * (f κ + g κ)
    exact ⟨by nlinarith, l₁.trans (Nat.mul_le_mul (by omega) (by omega))⟩

theorem fn_add (a b : Rate) (κ : ℕ) : (a + b).fn κ = a.fn κ * b.fn κ := by
  show κ ^ (a.d + b.d) * Nat.log 2 κ ^ (a.e + b.e) = _
  unfold Rate.fn; rw [pow_add, pow_add]; ring

theorem fn_smul (c : ℕ) (a : Rate) (κ : ℕ) : (c • a).fn κ = a.fn κ ^ c := by
  show κ ^ (c * a.d) * Nat.log 2 κ ^ (c * a.e) = _
  unfold Rate.fn; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm c, mul_comm c]

theorem mul {f g : ℕ → ℕ} {a b : Rate} (hf : IsTheta f a) (hg : IsTheta g b) :
    IsTheta (fun κ => f κ * g κ) (a + b) := by
  obtain ⟨C₁, K₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, K₂, hC₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, max K₁ K₂, by positivity, fun κ hκ => ?_⟩
  obtain ⟨u₁, l₁⟩ := h₁ κ (by omega)
  obtain ⟨u₂, l₂⟩ := h₂ κ (by omega)
  rw [fn_add]
  constructor
  · calc f κ * g κ ≤ (C₁ * a.fn κ) * (C₂ * b.fn κ) := Nat.mul_le_mul u₁ u₂
      _ = C₁ * C₂ * (a.fn κ * b.fn κ) := by ring
  · calc a.fn κ * b.fn κ ≤ (C₁ * f κ) * (C₂ * g κ) := Nat.mul_le_mul l₁ l₂
      _ = C₁ * C₂ * (f κ * g κ) := by ring

theorem pow {f : ℕ → ℕ} {a : Rate} (hf : IsTheta f a) (c : ℕ) :
    IsTheta (fun κ => f κ ^ c) (c • a) := by
  obtain ⟨C, K, hC, h⟩ := hf
  refine ⟨C ^ c, K, by positivity, fun κ hκ => ?_⟩
  obtain ⟨u, l⟩ := h κ hκ
  rw [fn_smul]
  constructor
  · calc f κ ^ c ≤ (C * a.fn κ) ^ c := Nat.pow_le_pow_left u c
      _ = C ^ c * a.fn κ ^ c := mul_pow _ _ _
  · calc a.fn κ ^ c ≤ (C * f κ) ^ c := Nat.pow_le_pow_left l c
      _ = C ^ c * f κ ^ c := mul_pow _ _ _

/-- Eventually positive. -/
theorem pos {f : ℕ → ℕ} {a : Rate} (hf : IsTheta f a) :
    ∃ K, ∀ κ, K ≤ κ → 1 ≤ f κ := by
  obtain ⟨C, K, hC, h⟩ := hf
  refine ⟨max K 2, fun κ hκ => ?_⟩
  have := (h κ (by omega)).2
  have := one_le_fn a (κ := κ) (by omega)
  by_contra hf; push Not at hf
  have : f κ = 0 := by omega
  simp_all

theorem two_pow_clog {f : ℕ → ℕ} {a : Rate} (hf : IsTheta f a) :
    IsTheta (fun κ => 2 ^ Nat.clog 2 (f κ)) a := by
  obtain ⟨K₀, hpos⟩ := hf.pos
  obtain ⟨C, K, hC, h⟩ := hf
  refine ⟨2 * C, max K K₀, by positivity, fun κ hκ => ?_⟩
  obtain ⟨u, l⟩ := h κ (by omega)
  have hp := hpos κ (by omega)
  have lo : f κ ≤ 2 ^ Nat.clog 2 (f κ) := Nat.le_pow_clog (by norm_num) _
  have hi : 2 ^ Nat.clog 2 (f κ) ≤ 2 * f κ := by
    rcases Nat.lt_or_ge 1 (f κ) with h1 | h1
    · have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
      have hc := Nat.clog_pos (b := 2) (by norm_num) h1
      have : 2 ^ Nat.clog 2 (f κ) = 2 * 2 ^ (Nat.clog 2 (f κ)).pred := by
        rw [← pow_succ']; exact congrArg _ (Nat.succ_pred_eq_of_pos hc).symm
      omega
    · have : f κ = 1 := by omega
      simp [this]
  constructor <;> nlinarith

theorem clog {f : ℕ → ℕ} {a : Rate} (hf : IsTheta f a) (hd : 1 ≤ a.d) :
    IsTheta (fun κ => Nat.clog 2 (f κ)) ⟨0, 1⟩ := by
  obtain ⟨C, K, hC, h⟩ := hf
  obtain ⟨E, hE⟩ := log_pow_le_mul a.e
  set A := Nat.clog 2 (C * (E + 1))
  set B := Nat.clog 2 C
  refine ⟨A + 2 * (a.d + 1) + B + 1, max (max K 2) (2 ^ (B + 1)), by omega, fun κ hκ => ?_⟩
  have hκ2 : 2 ≤ κ := by omega
  obtain ⟨u, l⟩ := h κ (by omega)
  have hlog := one_le_log hκ2
  simp only [Rate.fn, pow_zero, one_mul, pow_one]
  constructor
  · -- `f κ ≤ C κ^d (log κ)^e ≤ C (E + 1) κ^(d+1) ≤ 2^(A + (d+1)(log κ + 1))`
    have h1 : Nat.log 2 κ ^ a.e ≤ (E + 1) * κ :=
      (hE κ (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
    have hκlt : κ ≤ 2 ^ (Nat.log 2 κ + 1) := (Nat.lt_pow_succ_log_self (by norm_num) κ).le
    have h2 : f κ ≤ C * (E + 1) * κ ^ (a.d + 1) := by
      calc f κ ≤ C * (κ ^ a.d * Nat.log 2 κ ^ a.e) := u
        _ ≤ C * (κ ^ a.d * ((E + 1) * κ)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
        _ = C * (E + 1) * κ ^ (a.d + 1) := by ring
    have h3 : f κ ≤ 2 ^ (A + (a.d + 1) * (Nat.log 2 κ + 1)) := by
      rw [pow_add, pow_mul']
      calc f κ ≤ C * (E + 1) * κ ^ (a.d + 1) := h2
        _ ≤ 2 ^ A * (2 ^ (Nat.log 2 κ + 1)) ^ (a.d + 1) :=
          Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) _) (Nat.pow_le_pow_left hκlt _)
    have h4 := Nat.clog_le_of_le_pow h3
    have : (a.d + 1) * (Nat.log 2 κ + 1) ≤ 2 * (a.d + 1) * Nat.log 2 κ := by nlinarith
    nlinarith
  · -- `2^(log κ) ≤ κ ≤ C f κ ≤ 2^(B + clog (f κ))`
    have hκd : κ ≤ κ ^ a.d * Nat.log 2 κ ^ a.e := by
      have : κ ≤ κ ^ a.d := by
        calc κ = κ ^ 1 := (pow_one κ).symm
          _ ≤ κ ^ a.d := Nat.pow_le_pow_right (by omega) hd
      have : 1 ≤ Nat.log 2 κ ^ a.e := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h5 : 2 ^ Nat.log 2 κ ≤ 2 ^ (B + Nat.clog 2 (f κ)) := by
      rw [pow_add]
      calc 2 ^ Nat.log 2 κ ≤ κ := Nat.pow_log_le_self 2 (by omega)
        _ ≤ C * f κ := hκd.trans l
        _ ≤ 2 ^ B * 2 ^ Nat.clog 2 (f κ) :=
          Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) _) (Nat.le_pow_clog (by norm_num) _)
    have h6 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h5
    have hbig : B + 1 ≤ Nat.log 2 κ := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hc : 1 ≤ Nat.clog 2 (f κ) := by omega
    nlinarith

end IsTheta

namespace Size

theorem directOrder_isConst {e : Size} (h : e.isConst) :
    e.directOrder = (if 0 < e.evalK 0 then some 0 else none) := by
  unfold directOrder; rw [ite_eq_left h]

theorem pow2Order_isConst {e : Size} (h : e.isConst) : e.pow2Order = some 0 := by
  unfold pow2Order; rw [ite_eq_left h]

theorem const_sound {e : Size} (h : e.isConst) (hp : 0 < e.evalK 0) :
    IsTheta e.evalK 0 :=
  (IsTheta.const hp).congr fun κ => eval_of_isConst h 0 κ _ _

theorem const_pow2_sound {e : Size} (h : e.isConst) :
    IsTheta (fun κ => 2 ^ e.evalK κ) 0 :=
  (IsTheta.const (Nat.two_pow_pos (e.evalK 0))).congr fun κ =>
    congrArg _ (eval_of_isConst h 0 κ _ _)

/-- Both functions on a constant expression. -/
theorem directSound_of_isConst {e : Size} (hc : e.isConst) :
    (∀ r, e.directOrder = some r → IsTheta e.evalK r) ∧
    (∀ r, e.pow2Order = some r → IsTheta (fun κ => 2 ^ e.evalK κ) r) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [directOrder_isConst hc] at hr; split_ifs at hr with hp; cases hr; exact const_sound hc hp
  · rw [pow2Order_isConst hc] at hr; cases hr; exact const_pow2_sound hc

/-- **The certified order is the order.** If `directOrder e = some r`, then `e` is `Θ(κ^d (log₂ κ)^e)`
for `r = (d, e)`; likewise `2^e` for `pow2Order`. -/
theorem directOrder_sound_both (e : Size) :
    (∀ r, e.directOrder = some r → IsTheta e.evalK r) ∧
    (∀ r, e.pow2Order = some r → IsTheta (fun κ => 2 ^ e.evalK κ) r) := by
  by_cases hc : e.isConst
  · exact directSound_of_isConst hc
  have hn : ¬ e.isConst = true := hc
  induction e with
  | const n => simp [isConst] at hc
  | kappa =>
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold directOrder at hr; rw [ite_eq_right hn] at hr; cases hr; exact IsTheta.kappa
    · unfold pow2Order at hr; rw [ite_eq_right hn] at hr; cases hr
  | var x =>
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold directOrder at hr; rw [ite_eq_right hn] at hr; cases hr
    · unfold pow2Order at hr; rw [ite_eq_right hn] at hr; cases hr
  | add a b iha ihb =>
    have iha' := if h : a.isConst then directSound_of_isConst h else iha h h
    have ihb' := if h : b.isConst then directSound_of_isConst h else ihb h h
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold directOrder at hr; rw [ite_eq_right hn] at hr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hr
      obtain ⟨ra, ha, rb, hb, rfl⟩ := hr
      exact ((iha'.1 ra ha).add (ihb'.1 rb hb)).congr fun _ => rfl
    · unfold pow2Order at hr; rw [ite_eq_right hn] at hr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hr
      obtain ⟨ra, ha, rb, hb, rfl⟩ := hr
      exact ((iha'.2 ra ha).mul (ihb'.2 rb hb)).congr fun κ => by simp [eval, pow_add]
  | mul a b iha ihb =>
    have iha' := if h : a.isConst then directSound_of_isConst h else iha h h
    have ihb' := if h : b.isConst then directSound_of_isConst h else ihb h h
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold directOrder at hr; rw [ite_eq_right hn] at hr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hr
      obtain ⟨ra, ha, rb, hb, rfl⟩ := hr
      exact ((iha'.1 ra ha).mul (ihb'.1 rb hb)).congr fun _ => rfl
    · unfold pow2Order at hr; rw [ite_eq_right hn] at hr
      -- `2^(c a) = (2^a)^c`
      split at hr
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · rename_i c a' heq
        cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hr
        obtain ⟨r', h', rfl⟩ := hr
        exact ((ihb'.2 r' h').pow c).congr fun κ => by simp only [eval, evalK]; rw [← pow_mul, mul_comm]
      · rename_i a' c _ heq
        cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hr
        obtain ⟨r', h', rfl⟩ := hr
        exact ((iha'.2 r' h').pow c).congr fun κ => by simp [eval, pow_mul]
      · cases hr
  | clog2 a ih =>
    have ih' := if h : a.isConst then directSound_of_isConst h else ih h h
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold directOrder at hr; rw [ite_eq_right hn] at hr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨ra, ha, hr⟩ := hr
      split_ifs at hr with hd
      cases hr
      exact (ih'.1 ra ha).clog hd
    · unfold pow2Order at hr; rw [ite_eq_right hn] at hr
      exact (ih'.1 r hr).two_pow_clog
  | pow2 a ih =>
    have ih' := if h : a.isConst then directSound_of_isConst h else ih h h
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold directOrder at hr; rw [ite_eq_right hn] at hr
      exact ih'.2 r hr
    · unfold pow2Order at hr; rw [ite_eq_right hn] at hr; cases hr

theorem directOrder_sound {e : Size} {r : Rate} (h : e.directOrder = some r) : IsTheta e.evalK r :=
  (directOrder_sound_both e).1 r h

/-! ### Lower and upper bounds for expressions containing smaller unclassified terms

An individual term such as `⌈log₂ (log₂ κ)⌉` has no rate in the metric language. A sum
containing it may still have a tight rate. We use `0 ≤ ⌈log₂ x⌉ ≤ x` for an unclassified
logarithm and eliminate exact zeros such as `⌈log₂ 1⌉`. -/

private def addBound (a b : Size) : Size :=
  if a = .const 0 then b else if b = .const 0 then a else .add a b

private def mulBound (a b : Size) : Size :=
  if a = .const 0 ∨ b = .const 0 then .const 0 else .mul a b

private theorem eval_addBound (a b : Size) (κ : ℕ) :
    (addBound a b).evalK κ = a.evalK κ + b.evalK κ := by
  unfold addBound
  split_ifs <;> simp_all [evalK, eval]

private theorem eval_mulBound (a b : Size) (κ : ℕ) :
    (mulBound a b).evalK κ = a.evalK κ * b.evalK κ := by
  unfold mulBound
  split
  · rename_i h
    rcases h with rfl | rfl <;> simp [evalK, eval]
  · rfl

private def bounds : Size → Size × Size
  | .add a b =>
    let x := bounds a
    let y := bounds b
    (addBound x.1 y.1, addBound x.2 y.2)
  | .mul a b =>
    let x := bounds a
    let y := bounds b
    (mulBound x.1 y.1, mulBound x.2 y.2)
  | .clog2 a =>
    let e := clog2 a
    if e.isConst then (.const (e.evalK 0), .const (e.evalK 0))
    else if e.directOrder.isSome then (e, e)
    else (.const 0, (bounds a).2)
  | e => (e, e)

private theorem eval_bounds (e : Size) (κ : ℕ) :
    (bounds e).1.evalK κ ≤ e.evalK κ ∧ e.evalK κ ≤ (bounds e).2.evalK κ := by
  induction e with
  | add a b ha hb =>
    simp only [bounds, eval_addBound]
    exact ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2 hb.2⟩
  | mul a b ha hb =>
    simp only [bounds, eval_mulBound]
    exact ⟨Nat.mul_le_mul ha.1 hb.1, Nat.mul_le_mul ha.2 hb.2⟩
  | clog2 a ha =>
    simp only [bounds]
    split_ifs with hc
    · have h : (clog2 a).evalK 0 = (clog2 a).evalK κ := eval_of_isConst hc _ _ _ _
      exact ⟨h.le, h.ge⟩
    · exact ⟨le_rfl, le_rfl⟩
    · have h : Nat.clog 2 (a.evalK κ) ≤ a.evalK κ :=
        Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
      exact ⟨Nat.zero_le _, h.trans ha.2⟩
  | _ => exact ⟨le_rfl, le_rfl⟩

/-- The tight order in `κ`, certified directly or by two bounds of the same order. -/
def order (e : Size) : Option Rate :=
  match e.directOrder with
  | some r => some r
  | none =>
    if e.isConst then none else
    let (lo, hi) := bounds e
    let r := lo.directOrder
    if r = hi.directOrder then r else none

theorem order_isConst {e : Size} (h : e.isConst) :
    e.order = (if 0 < e.evalK 0 then some 0 else none) := by
  unfold order
  rw [directOrder_isConst h]
  by_cases hp : 0 < e.evalK 0 <;> simp [hp, h]

/-- Every successful classification bounds the original expression in both directions. -/
theorem order_sound {e : Size} {r : Rate} (h : e.order = some r) : IsTheta e.evalK r := by
  unfold order at h
  cases he : e.directOrder with
  | some s =>
    rw [he] at h
    exact directOrder_sound (he.trans h)
  | none =>
    rw [he] at h
    simp only at h
    split_ifs at h with hc hsame
    · obtain ⟨C, K, hC, hlo⟩ := directOrder_sound h
      obtain ⟨D, J, _, hhi⟩ := directOrder_sound (hsame.symm.trans h)
      refine ⟨max C D, max K J, hC.trans_le (le_max_left _ _), fun κ hκ => ?_⟩
      have ⟨h₁, h₂⟩ := eval_bounds e κ
      have ⟨hk, hj⟩ := max_le_iff.mp hκ
      exact ⟨h₂.trans (((hhi κ hj).1).trans (Nat.mul_le_mul_right _ (le_max_right _ _))),
        ((hlo κ hk).2).trans (Nat.mul_le_mul (le_max_left _ _) h₁)⟩

theorem order_sound_both (e : Size) :
    (∀ r, e.order = some r → IsTheta e.evalK r) ∧
    (∀ r, e.pow2Order = some r → IsTheta (fun κ => 2 ^ e.evalK κ) r) :=
  ⟨fun _ h => order_sound h, (directOrder_sound_both e).2⟩

theorem sound_of_isConst {e : Size} (_hc : e.isConst) :
    (∀ r, e.order = some r → IsTheta e.evalK r) ∧
    (∀ r, e.pow2Order = some r → IsTheta (fun κ => 2 ^ e.evalK κ) r) :=
  order_sound_both e

end Size

end Soundness

end SigabaNeo.Circuit
