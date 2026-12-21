import SigabaNeoStd.Foundations.PseudorandomOracle

/-!
# Single-program ideal obfuscation in the pseudorandom oracle model

Jain, Lin, Luo and Wichs, *The Pseudorandom Oracle Model and Ideal Obfuscation*, Definitions
6–7, and Diamond iO², §3.5, Definitions 5–6 and Figure 5.

One stateful simulator is chosen before the adversary. It receives a fresh handle, never
the key. Before the challenge it has no access to the submitted program. At the challenge
it receives the description length and gains black-box access, which it keeps afterwards.
Its three stages share a private programmable table for the designated handle.
-/

namespace SigabaNeo.Foundations

open SigabaNeo.DSL Filter

-- The problem instantiates the four public types with fixed-width bit vectors.
private noncomputable def width (X : Type) [HasBits X] : ℕ := ⨆ x : X, (bits x).length

/-- Route all adversary queries through the game so they cannot bypass the simulator.
The oracle's properties and query costs are unchanged. -/
def IdealObfuscation.mediated (O : Oracle) : Oracle := { O with isPublic := fun _ ↦ false }

-- Reopen just HGen and HEval to the honest algorithms. Hash and Program stay private.
private noncomputable def withPrO {Y : Type} (c : Call Y) : Call Y :=
  .ext fun E ↦ c.run { E with isPublic := fun i ↦ decide (i < 2) }

/-- A simulator can query the program on channel 0 after submission, and the hidden
handle's Hash and Program on channels 2 and 3 throughout. Keep only well-typed table
queries in the shared history. The black box and disabled channels are local to a call. -/
noncomputable def IdealObfuscation.withSimulator (X Y : Type) [HasBits X] [HasBits Y]
    {Z : Type} (box : Ext) (c : Call Z) : Call Z :=
  .ext fun E log ↦
    let allowed := fun (i : ℕ) (w : Bits) ↦ match i with
      | 2 => (fromBits w : Option X).isSome
      | 3 => (fromBits w : Option (X × Y)).isSome
      | _ => false
    let history := fun (localLog : List ExtEntry) ↦
      log ++ localLog.filter (fun e ↦ allowed e.1 e.2.1)
    let view : Ext := {
      ops := 4
      answer := fun localLog q ↦
        if q.1 == 0 then box.answer [] q
        else if allowed q.1 q.2 then E.answer (history localLog) q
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
      (S₁ : (hd : BitVec κ, st : Bits, op : ℕ, q : Bits) → (a : Bits, next : Bits))
      (S₂ : (hd : BitVec κ, st : Bits, size : Unary) → (c : ObfProg, next : Bits))
      (S₃ : (hd : BitVec κ, st : Bits, op : ℕ, q : Bits) → (a : Bits, next : Bits))
      (real : Bool) :=
    k ← $ BitVec κ
    hd ← (Call.oracle 0 (bits k) : Call (BitVec κ))
    var st : Bits := []
    var submitted : Option Programs := none
    let simulate := fun (p : Option Programs) (s : Bits) (op : ℕ) (q : Bits) ↦
      match p with
      | none => IdealObfuscation.withSimulator ProInput ProOutput {} (S₁ hd s op q)
      | some P => IdealObfuscation.withSimulator ProInput ProOutput (blackBox P)
          (S₃ hd s op q)
    oracle HGen (k' : BitVec κ) :=
      if real then (Call.oracle 0 (bits k') : Call Bits)
      else (a, next) ← simulate submitted st 0 (bits k'); st := next; a
    -- The simulator sees every query and may set a fresh point before answering.
    -- At hd the table determines the reply, including after the challenge.
    oracle HEval (h : BitVec κ, x : ProInput) :=
      if real then (Call.oracle 1 (bits (h, x)) : Call Bits)
      else (a, next) ← simulate submitted st 1 (bits (h, x)); st := next;
        if h == hd then (Call.oracle 2 (bits x) : Call Bits) else a
    oracle Challenge (P : Programs) once :=
      submitted := some P;
      if real then withPrO (Obf P)
      else (c, next) ← IdealObfuscation.withSimulator ProInput ProOutput (blackBox P)
        (S₂ hd st (unary (bits P).length)); st := next; c

  -- Require one mediated PrO, including its two private operations.
  requirement Model := sgbO.ops = 4
  requirement Correct (δ : ℕ → ℝ) := Pr[EvaluationError] ≤ δ κ
  requirement IdealSecure (t s : Growth) :=
    ∃ S₁ within s, ∃ S₂ within s, ∃ S₃ within s, DecisionHard (RealOrIdeal S₁ S₂ S₃) at t

/-- The PrO target is independent of the obfuscation target and the simulator cost.
Take δ identically zero for perfect correctness, or any nonnegative negligible bound. -/
sigaba problem IdealObfuscationInPrO (L M ℓ_in ℓ_out : ℕ → ℕ)
    (F : (κ : ℕ) → FunctionClass (BitVec (L κ)) (BitVec (M κ)))
    (H : StrongPRF.Family ℓ_in ℓ_out)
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
