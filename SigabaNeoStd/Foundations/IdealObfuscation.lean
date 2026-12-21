import SigabaNeoStd.Foundations.PseudorandomOracle

/-!
# Single-program ideal obfuscation in the pseudorandom oracle model

Jain, Lin, Luo and Wichs, *The Pseudorandom Oracle Model and Ideal Obfuscation*, Definitions
6–7, and Diamond iO2, §3.5, Definitions 5–6 and Figure 5.

`IdealObfuscation` compares an obfuscation and the real oracle with one stateful simulator
chosen before the adversary. Before the challenge the simulator has no access to the program.
At the challenge it receives the description length and gains black-box access, which it
keeps for subsequent queries. `IdealObfuscationInPrO` fixes the program class and the oracle
while leaving the obfuscated representation, implementation and costs to the submission.
-/

namespace SigabaNeo.Foundations

open SigabaNeo.DSL Filter

-- The problem instantiates the four public types with fixed-width bit vectors.
private noncomputable def width (X : Type) [HasBits X] : ℕ := ⨆ x : X, (bits x).length

/-- Route all adversary queries through the game so they cannot bypass the simulator.
The oracle's properties and query costs are unchanged. -/
def IdealObfuscation.mediated (O : Oracle) : Oracle := { O with isPublic := fun _ ↦ false }

-- The honest algorithms share both PrO channels and the game's history of real queries.
private noncomputable def withPrO {Y : Type} (c : Call Y) : Call Y :=
  .ext fun E ↦ c.run { E with isPublic := fun _ ↦ true }

-- A simulator call sees only its assigned interface. Discard its local query history
-- and preserve the real oracle's history. The stages share their explicit state.
private noncomputable def withOnly {Y : Type} (view : Ext) (c : Call Y) : Call Y :=
  .ext fun _ log ↦ (c.run view []).map fun (ys, _) ↦ (ys, log)

/-- Obfuscate one program and evaluate its obfuscation. The program and the PrO
may have different input and output widths. -/
sigaba primitive IdealObfuscation where
  types
    Input Output ProInput ProOutput ObfProg
    Programs ⊆ Input → Output
  given (unary κ, unary (width Input), unary (width Output),
    unary (width ProInput), unary (width ProOutput))
  algorithms
    Obf (P : Programs) → (c : ObfProg) randomized
    Eval (c : ObfProg, x : Input) → (y : Output)

  def blackBox (P : Programs) :=
    ({ ops := 1, answer := fun _ q ↦ PMF.pure (match fromBits q.2 with
      | some x => bits (P x)
      | none => []) } : Ext)

  game EvaluationError :=
    ((P : Programs), (x : Input)) ← receive
    c ← withPrO (Obf P)
    y ← withPrO (Eval c x)
    return y ≠ P x

  game RealOrIdeal
      (S₁ : (st : Bits, op : ℕ, q : Bits) → (a : Bits, next : Bits))
      (S₂ : (st : Bits, size : Unary) → (c : ObfProg, next : Bits))
      (S₃ : (st : Bits, op : ℕ, q : Bits) → (a : Bits, next : Bits))
      (real : Bool) :=
    var st : Bits := []
    var submitted : Option Programs := none
    let simulate := fun (p : Option Programs) (s : Bits) (op : ℕ) (q : Bits) ↦
      match p with
      | none => withOnly {} (S₁ s op q)
      | some P => withOnly (blackBox P) (S₃ s op q)
    oracle HGen (k : BitVec κ) :=
      if real then (Call.oracle 0 (bits k) : Call Bits)
      else (a, next) ← simulate submitted st 0 (bits k); st := next; a
    oracle HEval (hd : BitVec κ, x : ProInput) :=
      if real then (Call.oracle 1 (bits (hd, x)) : Call Bits)
      else (a, next) ← simulate submitted st 1 (bits (hd, x)); st := next; a
    oracle Challenge (P : Programs) once :=
      submitted := some P;
      if real then withPrO (Obf P)
      else (c, next) ← withOnly (blackBox P) (S₂ st (unary (bits P).length)); st := next; c

  -- Require exactly one copy of the two-channel PrO allowed by the problem.
  requirement Model := sgbO.ops = 2
  requirement Correct (δ : ℕ → ℝ) := Pr[EvaluationError] ≤ δ κ
  requirement IdealSecure (t s : Growth) :=
    ∃ S₁ within s, ∃ S₂ within s, ∃ S₃ within s, DecisionHard (RealOrIdeal S₁ S₂ S₃) at t

/-- The PrO target is independent of the obfuscation target and the simulator cost.
Take δ identically zero for perfect correctness, or any nonnegative negligible bound. -/
sigaba problem IdealObfuscationInPrO (L M ℓ_in ℓ_out : ℕ → ℕ)
    (F : (κ : ℕ) → FunctionClass (BitVec (L κ)) (BitVec (M κ)))
    (H : (κ : ℕ) → BitVec κ → BitVec (ℓ_in κ) → BitVec (ℓ_out κ))
    (δ : {e : ℕ → ℝ // (∀ κ, 0 ≤ e κ) ∧ ∀ d : ℕ, ∀ᶠ κ in atTop, e κ ≤ 1 / (κ : ℝ) ^ d})
    (proSecurity security simulatorCost : Growth) : IdealObfuscation where
  Input := BitVec (L κ)
  Output := BitVec (M κ)
  ProInput := BitVec (ℓ_in κ)
  ProOutput := BitVec (ℓ_out κ)
  Programs := F κ
  ObfProg := ?
  implementation := ?
  cost Obf Eval := ?
  Correct.δ := δ.val
  IdealSecure.t := security
  IdealSecure.s := simulatorCost
  assumptions := ? ⊆ []
  oracles := ? ⊆ [IdealObfuscation.mediated (PseudorandomOracle ℓ_in ℓ_out H proSecurity)]

end SigabaNeo.Foundations
