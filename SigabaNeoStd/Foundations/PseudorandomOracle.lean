import SigabaNeoStd.Foundations.StrongPRF

/-!
# Pseudorandom oracle with a hidden handle

Jain, Lin, Luo and Wichs, *The Pseudorandom Oracle Model and Ideal Obfuscation*, Definitions
4–5, and Diamond iO², §3.5, Definition 4.

`Ideal` fixes the two public operations using one uniform permutation. The PRF comes with
its evaluator, pointwise correctness and security. In particular the reference response
to `HEval (HGen k) x` is `H.eval κ k x` by `π.symm_apply_apply`.

`Programmable` specifies the simulator's table for one fresh hidden handle, including its
joint behaviour with all other handles and arbitrary key guesses. `HiddenHandleSecurity`
compares ordinary evaluation with an unprogrammed table. A particular simulator's writes
and auxiliary outputs must be justified together in the application security game.
-/

namespace SigabaNeo.Foundations

open SigabaNeo.DSL

-- The game samples a permutation. Its table of images determines it uniquely.
local instance {κ : ℕ} : HasBits (Equiv.Perm (BitVec κ)) where
  enc := ⟨fun π ↦ bits (fun i : Fin (2 ^ κ) ↦ π (BitVec.ofFin i)), by
    intro π σ h
    apply Equiv.ext
    intro x
    exact congrFun (HasBits.bits_injective h) x.toFin⟩

/-- The public PrO and one private random-function table for simulation. In the hidden-handle
experiments only the ideal evaluator at the designated handle uses the table. -/
sigaba oracle PseudorandomOracle (ℓ_in ℓ_out : ℕ → ℕ)
    (H : StrongPRF.Family ℓ_in ℓ_out) (t : Growth) where
  public algorithms
    HGen (k : BitVec κ) → (hd : BitVec κ)
    HEval (hd : BitVec κ, x : BitVec (ℓ_in κ)) → (y : BitVec (ℓ_out κ))
  private algorithms
    Hash (x : BitVec (ℓ_in κ)) → (y : BitVec (ℓ_out κ))
    Program (x : BitVec (ℓ_in κ), y : BitVec (ℓ_out κ)) → (ok : Bool)
  cost
    HGen := 0
    HEval := κ + ℓ_in κ
    Hash := κ + ℓ_in κ
    Program := κ + ℓ_in κ

  -- Machines can submit arbitrary words. Test the raw channels on malformed
  -- inputs too, so those queries cannot reveal extra information.
  game Permutation (real : Bool) :=
    π ← $ Equiv.Perm (BitVec κ)
    oracle Gen (w : Bits) :=
      match (fromBits w : Option (BitVec κ)) with
        | some k => if real then HGen k else π k
        | none => if real then (Call.oracle 0 w : Call Bits) else ([] : Bits)
    oracle Eval (w : Bits) :=
      match (fromBits w : Option (BitVec κ × BitVec (ℓ_in κ))) with
        | some (hd, x) => if real then HEval hd x else H.eval κ (π.symm hd) x
        | none => if real then (Call.oracle 1 w : Call Bits) else ([] : Bits)

  -- The tester of the private interface can write before the first evaluation.
  -- Reading or programming a point fixes it for the rest of this experiment.
  game LazyProgrammable (real : Bool) :=
    k ← $ BitVec κ
    hd ← HGen k
    send hd
    var T : BitVec (ℓ_in κ) ⇀ BitVec (ℓ_out κ) := ∅
    oracle Gen (k' : BitVec κ) := HGen k'
    oracle Eval (h : BitVec κ, x : BitVec (ℓ_in κ)) :=
      if h != hd then HEval h x
      else if real then Hash x
      else match T x with
        | some y => y
        | none => y ← $ BitVec (ℓ_out κ); T x := y; y
    oracle P (x : BitVec (ℓ_in κ), y : BitVec (ℓ_out κ)) :=
      if real then Program x y
      else if (T x).isSome then false
      else T x := y; true

  -- The public distinguisher gets the widths and hd, with no programming channel.
  -- All key guesses remain legal, including the key sampled by the challenger.
  game HiddenHandle (real : Bool) :=
    send (unary (ℓ_in κ))
    send (unary (ℓ_out κ))
    k ← $ BitVec κ
    hd ← HGen k
    send hd
    oracle Gen (k' : BitVec κ) := HGen k'
    oracle Eval (h : BitVec κ, x : BitVec (ℓ_in κ)) :=
      if real || h != hd then HEval h x else Hash x

  property Ideal := Adv[Permutation] = 0
  property Programmable := Adv[LazyProgrammable] = 0
  property HiddenHandleSecurity := DecisionHard HiddenHandle at t

end SigabaNeo.Foundations
