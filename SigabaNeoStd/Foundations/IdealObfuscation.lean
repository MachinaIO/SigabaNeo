import SigabaNeoDSL

/-!
# Single-program ideal obfuscation in an idealized model

Jain, Lin, Luo and Wichs, *The Pseudorandom Oracle Model and Ideal Obfuscation*,
Definitions 6–7.

The primitive is independent of any specific idealized model (such as the random oracle
or pseudorandom oracle model). A problem instantiates it with a mediated oracle having
`publicOps` public operations (channels `0 .. publicOps - 1`).

In the real branch (`real = true`), `Obf`, `Eval`, and the adversary's `Query` calls use
the model's public oracle operations. In the ideal branch (`real = false`), `S₁`, `S₂`,
and `S₃` share state `st`, answer all `Query` calls directly, and (from `Challenge`
onwards) receive only the program's description length and black-box evaluation access
`P(x)` on channel `0`, with no access to the underlying oracle.
-/

namespace SigabaNeo.Foundations

open SigabaNeo.DSL

private noncomputable def width (X : Type) [HasBits X] : ℕ := ⨆ x : X, (bits x).length

/-- Expose only the first `n` oracle channels (`0 .. n - 1`) to an honest algorithm. -/
private noncomputable def withPublic {Y : Type} (n : ℕ) (c : Call Y) : Call Y :=
  .ext fun E ↦ c.run { E with isPublic := fun i ↦ decide (i < n) }

/-- Run a simulator with only the given black-box oracle `box` (channel `0` evaluates `P`
after the challenge; empty before it), never exposing or mutating the real oracle history. -/
noncomputable def IdealObfuscation.withBlackBox {Z : Type} (box : Ext) (c : Call Z) : Call Z :=
  .ext fun _ log ↦ (c.run box []).map fun (ys, _) ↦ (ys, log)

/-- Obfuscate one program and evaluate its obfuscation in an arbitrary idealized model. -/
sigaba primitive IdealObfuscation where
  slots
    publicOps : ℕ
  types
    Input Output ObfProg
    Programs ⊆ Input → Output
  given (unary κ, unary (width Input), unary (width Output))
  algorithms
    Obf (P : Programs) → (c : ObfProg) randomized
    Eval (c : ObfProg, x : Input) → (y : Output)

  def blackBox (P : Programs) :=
    ({ ops := 1, answer := fun _ q ↦ PMF.pure (match fromBits q.2 with
      | some x => bits (P x)
      | none => []) } : Ext)

  game EvaluationError :=
    ((P : Programs), (x : Input)) ← receive
    c ← withPublic publicOps (Obf P)
    y ← withPublic publicOps (Eval c x)
    return y ≠ P x

  game RealOrIdeal
      (S₁ : (st : Bits, op : ℕ, q : Bits) → (ans : Bits, next : Bits))
      (S₂ : (st : Bits, size : Unary) → (c : ObfProg, next : Bits))
      (S₃ : (st : Bits, op : ℕ, q : Bits) → (ans : Bits, next : Bits))
      (real : Bool) :=
    var st : Bits := []
    var submitted : Option Programs := none
    oracle Query (op : ℕ, q : Bits) :=
      if op < publicOps then
        if real then (Call.oracle op q : Call Bits)
        else match submitted with
          | none =>
            (ans, next) ← IdealObfuscation.withBlackBox {} (S₁ st op q);
            st := next;
            ans
          | some P =>
            (ans, next) ← IdealObfuscation.withBlackBox (blackBox P) (S₃ st op q);
            st := next;
            ans
      else ([] : Bits)
    oracle Challenge (P : Programs) once :=
      submitted := some P;
      if real then withPublic publicOps (Obf P)
      else (c, next) ← IdealObfuscation.withBlackBox (blackBox P)
        (S₂ st (unary (bits P).length)); st := next; c

  -- Mediated oracle: at least one channel (for the simulator's black-box slot) and no
  -- direct public channels that would let the adversary bypass `Query`.
  requirement Model := max 1 publicOps ≤ sgbO.ops ∧ ∀ i, sgbO.isPublic i = false
  requirement Correct (δ : ℕ → ℝ) := Pr[EvaluationError] ≤ δ κ
  requirement IdealSecure (t s : Growth) :=
    ∃ S₁ within s, ∃ S₂ within s, ∃ S₃ within s, DecisionHard (RealOrIdeal S₁ S₂ S₃) at t

end SigabaNeo.Foundations
