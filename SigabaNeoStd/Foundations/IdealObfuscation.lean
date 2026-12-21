import SigabaNeoStd.Foundations.PseudorandomOracle

/-!
# Single-program ideal obfuscation in the pseudorandom oracle model

Jain, Lin, Luo and Wichs, *The Pseudorandom Oracle Model and Ideal Obfuscation*, Definitions
6–7, and Diamond iO², §3.5, Definitions 5–6 and Figure 5.

One stateful simulator is chosen before the adversary. Its stages receive the handle of
one fresh uniform key. At the challenge the simulator receives the description length and
gains black-box access to the program, which it keeps afterwards.

Only the ideal branch can route an evaluation at this handle to the simulator's table.
Submitting the matching key to HGen closes that route. A prior table access makes this
a simulation fault, which counts in the distinguishing experiment. The game can detect
a matching query using the public interface. A reduction must still justify any auxiliary
information it supplies, including any other source of key leakage.
-/

namespace SigabaNeo.Foundations

open SigabaNeo.DSL Filter

-- The problem instantiates the four public types with fixed-width bit vectors.
private noncomputable def width (X : Type) [HasBits X] : ℕ := ⨆ x : X, (bits x).length

/-- Route adversary queries through the game. Require a model witness before the
universal quantifier over oracle implementations in Spec. -/
def IdealObfuscation.mediated (O : Oracle) (_existsImpl : ∃ I, O.Holds I) : Oracle :=
  { O with isPublic := fun _ ↦ false }

-- Reopen just HGen and HEval to the honest algorithms. Hash and Program stay private.
private noncomputable def withPrO {Y : Type} (c : Call Y) : Call Y :=
  .ext fun E ↦ c.run { E with isPublic := fun i ↦ decide (i < 2) }

/-- Channel 0 gives black-box access after submission. Channels 2 and 3 are the
simulation table while the key is hidden. Only valid table calls enter shared history. -/
noncomputable def IdealObfuscation.withSimulator (X Y : Type) [HasBits X] [HasBits Y]
    {Z : Type} (matched : Bool) (box : Ext) (c : Call Z) : Call Z :=
  .ext fun E log ↦
    let allowed := fun (i : ℕ) (w : Bits) ↦ !matched && match i with
      | 2 => (fromBits w : Option X).isSome
      | 3 => (fromBits w : Option (X × Y)).isSome
      | _ => false
    let history := fun (localLog : List ExtEntry) ↦
      log ++ localLog.filter (fun e ↦ allowed e.1 e.2.1)
    let view : Ext := {
      ops := 4
      answer := fun localLog q ↦
        if q.1 == 0 then box.answer [] q
        else if matched && q.1 == 3 then PMF.pure (bits false)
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

  -- A read fixes a point just as a successful write does. Check the challenger's
  -- shared history so the simulator cannot clear this flag by changing its state.
  def tableUsed :=
    (Call.ext (fun _ log ↦
      let used := log.any fun e ↦ e.1 == 2 || (e.1 == 3 && e.2.2 == bits true)
      PMF.pure ([bits used], log)) : Call Bool)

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
    var matched : Bool := false
    let simulate := fun (known : Bool) (p : Option Programs) (s : Bits) (op : ℕ) (q : Bits) ↦
      match p with
      | none => IdealObfuscation.withSimulator ProInput ProOutput known {} (S₁ hd s op q)
      | some P => IdealObfuscation.withSimulator ProInput ProOutput known (blackBox P)
          (S₃ hd s op q)
    -- Test the public handle, since π(k') = hd iff k' is the corresponding key.
    -- No stage after setup needs the sampled key or an inverse oracle. A late match
    -- or an alias for the target counts against the simulation.
    oracle HGen (k' : BitVec κ) :=
      h' ← (Call.oracle 0 (bits k') : Call (BitVec κ));
      if real then h'
      else if h' == hd then
        matched := true; used ← tableUsed; if used then Body.fault else hd
      else (a, next) ← simulate matched submitted st 0 (bits k'); st := next;
        if a == bits hd then Body.fault else a
    oracle HEval (h : BitVec κ, x : ProInput) :=
      if real || (matched && h == hd) then (Call.oracle 1 (bits (h, x)) : Call Bits)
      else (a, next) ← simulate matched submitted st 1 (bits (h, x)); st := next;
        if h == hd then (Call.oracle 2 (bits x) : Call Bits) else a
    oracle Challenge (P : Programs) once :=
      submitted := some P;
      if real then withPrO (Obf P)
      else (c, next) ← IdealObfuscation.withSimulator ProInput ProOutput matched (blackBox P)
        (S₂ hd st (unary (bits P).length)); st := next; c

  -- Require one mediated PrO, including its two private operations.
  requirement Model := sgbO.ops = 4
  requirement Correct (δ : ℕ → ℝ) := Pr[EvaluationError] ≤ δ κ
  requirement IdealSecure (t s : Growth) :=
    ∃ S₁ within s, ∃ S₂ within s, ∃ S₃ within s, DecisionHard (RealOrIdeal S₁ S₂ S₃) at t

/-- The PrO target is independent of the obfuscation target and the simulator cost.
The chosen H and target must admit at least one oracle satisfying all three properties. -/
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
