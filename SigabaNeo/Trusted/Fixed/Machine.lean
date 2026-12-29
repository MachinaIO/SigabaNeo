import SigabaNeo.Trusted.Fixed.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Cslib.Probability.PMF
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Clocked machines on finite typed interfaces

The machine sees an explicit, independent uniform coin string after its input. The
machine and the bounds are part of the certificate. A fixed-shape realization does
not imply a uniform polynomial clock for a family of shapes.
-/

namespace SigabaNeo.Fixed
open Turing

variable {Γ Δ : List Ty} {n : Nat}

def word (v : BitVec n) : List Bool := List.ofFn fun i : Fin n ↦ v[i.val]

theorem word_inj : Function.Injective (word (n := n)) := by
  intro a b h
  exact BitVec.eq_of_getElem_eq fun i hi ↦ congrFun (List.ofFn_injective h) ⟨i, hi⟩

def encode {Γ : List Ty} : Env Γ → List Bool
  | .nil => []
  | .cons x xs => word x.data ++ encode xs

theorem encode_size (x : Env Γ) :
    (encode x).length = (Γ.map Ty.width).sum := by
  induction x with
  | nil => rfl
  | cons x xs ih => simp [encode, word, ih]

theorem encode_inj : Function.Injective (encode (Γ := Γ)) := by
  intro a
  induction a with
  | nil => intro b _; cases b; rfl
  | cons x xs ih =>
    intro b h
    cases b with
    | cons y ys =>
      simp only [encode] at h
      obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [word])
      have : x = y := congrArg Val.mk (word_inj h₁)
      rw [this, ih h₂]

abbrev Tape (n : Nat) := Fin (2 ^ n)

def inputCode (Γ : List Ty) (n : Nat) : (Env Γ × Tape n) ↪ List Bool where
  toFun x := encode x.1 ++ word (BitVec.ofFin x.2)
  inj' := by
    intro a b h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [encode_size, encode_size])
    exact Prod.ext (encode_inj h₁) (congrArg BitVec.toFin (word_inj h₂))

def outputCode (Δ : List Ty) : Env Δ ↪ List Bool := ⟨encode, encode_inj⟩

noncomputable def law {α : Type} (n : Nat) (f : Tape n → α) : PMF α :=
  (Cslib.Probability.PMF.uniformOfFintype (Tape n)).map f

def Circuit.output (g : Circuit Γ Δ) (x : Env Γ) (r : Tape g.coins) : Env Δ :=
  g.run x (BitVec.ofFin r)

noncomputable def Circuit.law (g : Circuit Γ Δ) (x : Env Γ) : PMF (Env Δ) :=
  Fixed.law g.coins (g.output x)

/-- A finite-control TM with a strict budget on every input and random tape. -/
structure Machine (Γ Δ : List Ty) where
  coins : Nat
  output : Env Γ → Tape coins → Env Δ
  tapes : Nat
  State : Type
  finite : Finite State
  tm : MultiTapeTM tapes Bool State
  time : Nat
  space : Nat
  correct : tm.ComputesFunInTimeAndSpace (inputCode Γ coins) (outputCode Δ)
    (Function.uncurry output) (fun _ ↦ time) (fun _ ↦ space)

noncomputable def Machine.law (m : Machine Γ Δ) (x : Env Γ) : PMF (Env Δ) :=
  Fixed.law m.coins (m.output x)

/-- Charge a dense deterministic transition table, a clock, and coin preparation.
Each state has three input symbols and three symbols per work head (including blank).
This is a reference description charge, not the size of the Lean proof. -/
noncomputable def Machine.cost (m : Machine Γ Δ) : Nat :=
  letI := m.finite
  let states := Nat.card m.State
  1 + m.time + m.coins + states * 3 ^ (m.tapes + 1) *
    (4 + 4 * m.tapes + Nat.size states)

abbrev Test (Γ : List Ty) := Machine Γ [.bit]

/-- Challenge laws can depend on the submitted algorithms. Only TMs are quantified. -/
structure Game (Γ : List Ty) where
  real : PMF (Env Γ)
  ideal : PMF (Env Γ)

noncomputable def Game.gain (g : Game Γ) (a : Test Γ) : ℝ :=
  let accept := fun d : PMF (Env Γ) ↦ ((d.bind a.law) (.cons (Val.flag true) .nil)).toReal
  (accept g.real - accept g.ideal) ^ 2

def Game.Hard (g : Game Γ) (budget : ℝ) : Prop :=
  ∀ a : Test Γ, budget * g.gain a ≤ (a.cost : ℝ)

/-- From each target test produce a source TM, with explicit cost and gain bounds. -/
structure Reduction (source : Game Γ) (target : Game Δ) (factor : Nat) where
  reduce : Test Δ → Test Γ
  cost : ∀ a, (reduce a).cost ≤ factor * a.cost
  gain : ∀ a, target.gain a ≤ source.gain (reduce a)

theorem Reduction.transfer {s : Game Γ} {t : Game Δ} {k : Nat}
    (r : Reduction s t k) {b : ℝ} (hb : 0 ≤ b) (hk : 0 < k)
    (h : s.Hard (k * b)) : t.Hard b := by
  intro a
  have h₁ := h (r.reduce a)
  have h₂ : ((r.reduce a).cost : ℝ) ≤ k * (a.cost : ℝ) := by exact_mod_cast r.cost a
  have h₃ := mul_le_mul_of_nonneg_left (r.gain a) hb
  apply h₃.trans
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by exact_mod_cast hk)
  rw [← mul_assoc]
  exact h₁.trans h₂

end SigabaNeo.Fixed
