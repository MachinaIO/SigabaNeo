import SigabaNeoStd.Foundations.PseudorandomOracle

/-!
# Single-program ideal obfuscation in the pseudorandom oracle model

Jain, Lin, Luo and Wichs, *The Pseudorandom Oracle Model and Ideal Obfuscation*, Definitions
6–7, and Diamond iO², §3.5, Definitions 5–6 and Figure 5.

One uniform key is represented by its handle alone. Only ideal evaluation at this
handle uses the private table. HGen and all other HEval calls follow the public PrO.
The simulator may program a fresh point on demand before its answer is read. It gets
black-box access to the submitted program at the challenge and keeps it afterwards.

The challenge returns the obfuscation. The simulator can include the handle in it.
IdealSecure must justify the entire view, including the programmed responses.
-/

namespace SigabaNeo.Foundations

open SigabaNeo.DSL Filter

-- The problem instantiates the four public types with fixed-width bit vectors.
private noncomputable def width (X : Type) [HasBits X] : ℕ := ⨆ x : X, (bits x).length

/-- Route adversary queries through the game. Require a model witness before the
universal quantifier over oracle implementations in Spec. -/
def IdealObfuscation.mediated (O : Oracle) (_existsImpl : ∃ I, O.Holds I) : Oracle :=
  { O with isPublic := fun _ ↦ false }

-- The honest algorithms have both public PrO channels.
private noncomputable def withPrO {Y : Type} (c : Call Y) : Call Y :=
  .ext fun E ↦ c.run { E with isPublic := fun i ↦ decide (i < 2) }

/-- Channel 0 evaluates the submitted program after the challenge. Channels 2 and 3
read and program the single shared table. The public PrO history is never exposed to a
simulator. Replay only its table calls in the enclosing game, in their original order. -/
noncomputable def IdealObfuscation.withSimulator {Z : Type} (box : Ext) (c : Call Z) : Call Z :=
  .ext fun E log ↦
    let table := fun i : ℕ ↦ i == 2 || i == 3
    let history := fun localLog : List ExtEntry ↦ log ++ localLog.filter (fun e ↦ table e.1)
    let view : Ext := {
      ops := 4
      answer := fun localLog q ↦
        if q.1 == 0 then box.answer [] q
        else if table q.1 then E.answer (history localLog) q
        else PMF.pure [] }
    (c.run view []).map fun (ys, localLog) ↦ (ys, history localLog)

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
      (S₁ : (hd : BitVec κ, st : Bits, x : ProInput) → (next : Bits))
      (S₂ : (hd : BitVec κ, st : Bits, size : Unary) → (c : ObfProg, next : Bits))
      (S₃ : (hd : BitVec κ, st : Bits, x : ProInput) → (next : Bits))
      (real : Bool) :=
    k ← $ BitVec κ
    hd ← (Call.oracle 0 (bits k) : Call (BitVec κ))
    var st : Bits := []
    var submitted : Option Programs := none
    let prepare := fun (p : Option Programs) (s : Bits) (x : ProInput) ↦
      match p with
      | none => IdealObfuscation.withSimulator {} (S₁ hd s x)
      | some P => IdealObfuscation.withSimulator (blackBox P) (S₃ hd s x)
    oracle HGen (k' : BitVec κ) := (Call.oracle 0 (bits k') : Call (BitVec κ))
    -- Run the simulator before the table read. In particular S₃ sees each
    -- adaptively chosen input during evaluation and can still program a fresh point.
    oracle HEval (h : BitVec κ, x : ProInput) :=
      if real || h != hd then (Call.oracle 1 (bits (h, x)) : Call ProOutput)
      else next ← prepare submitted st x; st := next;
        (Call.oracle 2 (bits x) : Call ProOutput)
    oracle Challenge (P : Programs) once :=
      submitted := some P;
      if real then withPrO (Obf P)
      else (c, next) ← IdealObfuscation.withSimulator (blackBox P)
        (S₂ hd st (unary (bits P).length)); st := next; c

  requirement Model := sgbO.ops = 4
  requirement Correct (δ : ℕ → ℝ) := Pr[EvaluationError] ≤ δ κ
  requirement IdealSecure (t s : Growth) :=
    ∃ S₁ within s, ∃ S₂ within s, ∃ S₃ within s, DecisionHard (RealOrIdeal S₁ S₂ S₃) at t

/-- The PrO target is independent of the obfuscation target and the simulator cost.
The chosen H and target must satisfy the hidden-key security condition. -/
sigaba problem IdealObfuscationInPrO (L M ℓ_in ℓ_out : ℕ → ℕ)
    (F : (κ : ℕ) → FunctionClass (BitVec (L κ)) (BitVec (M κ)))
    (H : (κ : ℕ) → BitVec κ → BitVec (ℓ_in κ) → BitVec (ℓ_out κ))
    (δ : {e : ℕ → ℝ // (∀ κ, 0 ≤ e κ) ∧ ∀ d : ℕ, ∀ᶠ κ in atTop, e κ ≤ 1 / (κ : ℝ) ^ d})
    (proSecurity security simulatorCost : Growth)
    (existsImpl : ∃ I, (PseudorandomOracle ℓ_in ℓ_out H proSecurity).Holds I) :
    IdealObfuscation where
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
  oracles := ? ⊆
    [IdealObfuscation.mediated (PseudorandomOracle ℓ_in ℓ_out H proSecurity) existsImpl]

end SigabaNeo.Foundations
