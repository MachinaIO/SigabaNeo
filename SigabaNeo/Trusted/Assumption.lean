import SigabaNeo.Trusted.Program
import SigabaNeo.Trusted.Size.Bound

namespace SigabaNeo

open Cslib

/-- What an attacker is given: a decision problem (two laws on encoded instances) or a search
problem (a law on encoded instances with their sets of encoded solutions). -/
inductive Problem where
  /-- Distinguish `real` from `ideal`; the attacker outputs `[true]` for "real". -/
  | decision (real ideal : PMF (List Bool))
  /-- Output a solution of the instance. -/
  | search (instances : PMF (List Bool × Set (List Bool)))

namespace Problem

/-- The attacker's gain: the squared advantage, or the success probability. -/
noncomputable def gain : Problem → Program → ℝ
  | .decision real ideal, A => (A.acceptProb real - A.acceptProb ideal) ^ 2
  | .search instances, A => A.solveProb instances

theorem gain_nonneg (P : Problem) (A : Program) : 0 ≤ P.gain A := by
  cases P with
  | decision real ideal => exact sq_nonneg _
  | search instances => exact A.solveProb_nonneg instances

theorem gain_le_one (P : Problem) (A : Program) : P.gain A ≤ 1 := by
  cases P with
  | decision real ideal =>
    have h1 := A.acceptProb_nonneg real
    have h2 := A.acceptProb_le_one real
    have h3 := A.acceptProb_nonneg ideal
    have h4 := A.acceptProb_le_one ideal
    show (A.acceptProb real - A.acceptProb ideal) ^ 2 ≤ 1
    nlinarith
  | search instances => exact A.solveProb_le_one instances

end Problem

open Filter Topology

/-- Eventually every program pays the stated cost per unit gain. -/
def HardGame {ops : ℕ} (gain : ℕ → Program ops → ℝ) (t : Size .bound) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ A : Program ops,
    t.bound (-ε) n * gain n A ≤ A.cost

def Hard (P : ℕ → Problem) := HardGame (fun n => (P n).gain)

/-- `HardGame` for programs whose oracle queries are charged: at index `n`, a query `q` costs
`c n q` (the oracles of a submission, docs/DSL.md, §2.5). -/
def HardGameWith {ops : ℕ} (c : ℕ → Fin ops × List Bool → ℕ) (gain : ℕ → Program ops → ℝ)
    (t : Size .bound) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ A : Program ops,
    t.bound (-ε) n * gain n A ≤ A.costWith (c n)

/-- Charging the queries only makes a game harder. -/
theorem HardGame.withCost {ops : ℕ} {gain : ℕ → Program ops → ℝ} {t : Size .bound}
    (h : HardGame gain t) (c : ℕ → Fin ops × List Bool → ℕ) : HardGameWith c gain t := by
  intro ε hε
  filter_upwards [h ε hε] with n hn A
  exact (hn A).trans (by exact_mod_cast A.cost_le_costWith (c n))

/-- Free queries: `HardGameWith` is `HardGame`. -/
theorem hardGameWith_zero {ops : ℕ} {gain : ℕ → Program ops → ℝ} {t : Size .bound} :
    HardGameWith (fun _ _ => 0) gain t ↔ HardGame gain t := by
  simp [HardGameWith, HardGame, Program.costWith_zero]

/-- Strictly weaker targets have an eventual lower bound with no coefficient slack.
This gives finite-size reductions a common threshold for all adversaries. -/
theorem HardGame.eventually_bound_of_lt {ops : ℕ} {gain : ℕ → Program ops → ℝ}
    {t u : Size .bound} (h : HardGame gain u) (hlt : t < u) (hg : ∀ n A, 0 ≤ gain n A) :
    ∀ᶠ n in atTop, ∀ A, t.bound 0 n * gain n A ≤ A.cost := by
  obtain ⟨δ, η, hδ, hη, _, hs⟩ := Size.separates hlt zero_lt_one
  filter_upwards [hs, h η hη, t.scale_pos] with n hs hu hp
  intro A
  apply le_trans _ (hu A)
  apply mul_le_mul_of_nonneg_right _ (hg n A)
  apply le_trans _ hs.le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith : (t.c : ℝ) + 0 ≤ t.c + δ) hp.le

/-- A witness meets the slackened bound on an unbounded set of indices. -/
def AttackWitness (P : ℕ → Problem) (t : Size .bound) (ε : ℝ) (A : ℕ → Program) : Prop :=
  ∃ᶠ n in atTop, 0 < (P n).gain (A n) ∧
    ((A n).cost : ℝ) ≤ t.bound ε n * (P n).gain (A n)

def Broken (P : ℕ → Problem) (t : Size .bound) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A, AttackWitness P t ε A

theorem Broken.not_hard {P : ℕ → Problem} {t u : Size .bound} (h : Broken P t) (hlt : t < u) :
    ¬ Hard P u := by
  intro hh
  obtain ⟨δ, η, hδ, hη, -, sep⟩ := Size.separates hlt zero_lt_one
  obtain ⟨A, hA⟩ := h δ hδ
  obtain ⟨n, ⟨hp, hc⟩, hs, hl⟩ := (hA.and_eventually (sep.and (hh η hη))).exists
  exact (mul_lt_mul_of_pos_right hs hp).not_ge ((hl (A n)).trans hc)

theorem Hard.mono {P : ℕ → Problem} {t u : Size .bound} (h : Hard P u) (hle : t ≤ u) :
    Hard P t := by
  rcases hle.lt_or_eq with hlt | rfl
  · intro ε hε
    obtain ⟨δ, η, hδ, hη, -, sep⟩ := Size.separates hlt hε
    filter_upwards [sep, h η hη, t.scale_pos] with n hn hh hp
    intro A
    apply le_trans _ (hh A)
    apply mul_le_mul_of_nonneg_right _ ((P n).gain_nonneg A)
    apply le_trans _ hn.le
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith : (t.c : ℝ) + -ε ≤ t.c + δ) hp.le)
  · exact h

theorem Hard.subst {P : ℕ → Problem} {t : Size .bound} (h : Hard P t) (s : Subst)
    (r : ℚ) (hr : 0 < r) (hc : (r : ℝ) ≤ t.substCoeff s) :
    Hard (fun n => P (s.eval n)) (t.substBound s r hr hc) := by
  intro ε hε
  let f := (s.α : ℝ) ^ (t.d : ℝ) * (s.k : ℝ) ^ (t.e : ℝ)
  have ha : 0 < (s.α : ℝ) := by exact_mod_cast s.α_pos
  have hk : 0 < (s.k : ℝ) := by exact_mod_cast s.k_pos
  have hf : 0 < f := mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hk _)
  let η := ε / (2 * f)
  have hη : 0 < η := div_pos hε (by positivity)
  have hcf : (r : ℝ) ≤ t.c * f := by simpa [Size.substCoeff, f, mul_assoc] using hc
  have hηf : η * f = ε / 2 := by dsimp [η]; field_simp
  have hlt : (r : ℝ) - ε < ((t.c : ℝ) - η) * f := by nlinarith
  have hlim := (s.scale_ratio t r hr hc).const_mul ((t.c : ℝ) - η)
  filter_upwards [hlim.eventually_const_lt hlt, (t.substBound s r hr hc).scale_pos,
    s.eval_top.eventually (h η hη)] with n hratio hp hh
  intro A
  apply le_trans _ (hh A)
  apply mul_le_mul_of_nonneg_right _ ((P (s.eval n)).gain_nonneg A)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  change ((r : ℝ) + -ε) * _ ≤ ((t.c : ℝ) + -η) * _
  rw [← sub_eq_add_neg, ← sub_eq_add_neg]
  change _ < ((t.c : ℝ) - η) * (_ / _) at hratio
  rw [← mul_div_assoc, lt_div_iff₀ hp] at hratio
  exact hratio.le

structure Assumption where
  Shape : Type
  problem : Shape → ℕ → Problem
  H : Shape → Size .bound

def Assumption.HardAt (a : Assumption) (θ : a.Shape) := Hard (a.problem θ)
def Assumption.Holds (a : Assumption) : Prop := ∀ θ, a.HardAt θ (a.H θ)
def Assumption.Attack (a : Assumption) (θ : a.Shape) := Broken (a.problem θ)

theorem Assumption.Attack.not_hardAt {a : Assumption} {θ : a.Shape} {t u : Size .bound}
    (h : a.Attack θ t) (hu : t < u) : ¬ a.HardAt θ u := Broken.not_hard h hu

structure Registry where
  Name : Type
  Shape : Name → Type
  problem : (n : Name) → Shape n → ℕ → Problem

namespace Registry

def Strength (R : Registry) := (n : R.Name) → R.Shape n → Size .bound

def Holds (R : Registry) (H : R.Strength) (n : R.Name) : Prop :=
  ∀ θ, Hard (R.problem n θ) (H n θ)

theorem Holds.mono {R : Registry} {H H' : R.Strength} {n : R.Name} (h : R.Holds H n)
    (hle : ∀ θ, H' n θ ≤ H n θ) : R.Holds H' n := fun θ => (h θ).mono (hle θ)

def of {Name : Type} (as : Name → Assumption) : Registry where
  Name := Name
  Shape n := (as n).Shape
  problem n := (as n).problem

def initial {Name : Type} (as : Name → Assumption) : (of as).Strength := fun n => (as n).H

theorem holds_initial {Name : Type} {as : Name → Assumption} {n : Name} (h : (as n).Holds) :
    (of as).Holds (initial as) n := h

/-- A revised schedule changes exactly the challenged entry. -/
def lower (R : Registry) [DecidableEq R.Name] [∀ n, DecidableEq (R.Shape n)]
    (H : R.Strength) (n : R.Name) (θ : R.Shape n) (t : Size .bound)
    (_ : Broken (R.problem n θ) t) (_ : t < H n θ) : R.Strength :=
  Function.update H n (Function.update (H n) θ t)

theorem lower_le {R : Registry} [DecidableEq R.Name] [∀ n, DecidableEq (R.Shape n)]
    (H : R.Strength) (n : R.Name) (θ : R.Shape n) (t : Size .bound)
    (hb : Broken (R.problem n θ) t) (hlt : t < H n θ) (i : R.Name) (j : R.Shape i) :
    R.lower H n θ t hb hlt i j ≤ H i j := by
  by_cases hi : i = n
  · subst i
    by_cases hj : j = θ
    · subst j; simpa [lower, Function.update] using hlt.le
    · simp [lower, Function.update, hj]
  · simp [lower, Function.update, hi]

end Registry

structure Premise (R : Registry) where
  n : R.Name
  θ : R.Shape n
  σ : Subst
  T : Size .bound

namespace Premise

def Holds {R : Registry} (d : Premise R) : Prop :=
  Hard (fun i => R.problem d.n d.θ (d.σ.eval i)) d.T

/-- Validity accepts any certified lower rounding strong enough for the requested target. -/
def Valid {R : Registry} (H : R.Strength) (d : Premise R) : Prop :=
  (H d.n d.θ).covers d.σ d.T

instance {R : Registry} (H : R.Strength) (d : Premise R) : Decidable (d.Valid H) :=
  inferInstanceAs (Decidable ((H d.n d.θ).covers d.σ d.T))

theorem hardAt {R : Registry} {H : R.Strength} {d : Premise R}
    (hv : d.Valid H) (h : R.Holds H d.n) : d.Holds := by
  obtain ⟨r, hr, hc, hle⟩ := (Size.covers_iff ..).mp hv
  exact ((h d.θ).subst d.σ r hr hc).mono hle

end Premise

end SigabaNeo
