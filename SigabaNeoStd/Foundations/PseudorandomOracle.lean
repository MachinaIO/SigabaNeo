import SigabaNeoDSL

/-!
# Pseudorandom oracle with a hidden handle

Jain, Lin, Luo and Wichs, *The Pseudorandom Oracle Model and Ideal Obfuscation*, Definitions
4–5, and Diamond iO2, §3.5, Definition 4.

`Ideal` fixes the public interface using one uniform permutation π. `HiddenHandleSecurity`
compares evaluation at the handle of a fresh uniform key with a private random function.
Both properties constrain the same family of implementations. The second property is a
computational condition on the model at the specified target. Declaring the oracle does
not establish that a particular family H meets that target.

The challenger alone writes the ideal table. The first value set at each input persists,
as for `RandomOracle`. As in other DSL games, queries to the challenger cost machine steps.
The algorithm prices below apply to direct calls by submissions.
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

/-- `HGen k` returns π(k) and `HEval hd x` returns H(π⁻¹(hd), x). Only the hash on x
incurs an extra charge. The handle and tuple framing do not contribute to its cost. -/
sigaba oracle PseudorandomOracle (ℓ_in ℓ_out : ℕ → ℕ)
    (H : (κ : ℕ) → BitVec κ → BitVec (ℓ_in κ) → BitVec (ℓ_out κ)) (t : Growth) where
  public algorithms
    HGen (k : BitVec κ) → (hd : BitVec κ)
    HEval (hd : BitVec κ, x : BitVec (ℓ_in κ)) → (y : BitVec (ℓ_out κ))
  cost
    HGen := 0
    HEval := κ + ℓ_in κ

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
        | some (hd, x) => if real then HEval hd x else H κ (π.symm hd) x
        | none => if real then (Call.oracle 1 w : Call Bits) else ([] : Bits)

  -- The challenger sends the public widths and the handle. All key guesses remain
  -- legal. Only at hd in the ideal world can the challenger program a fresh point.
  game HiddenHandle
      (choose : BitVec κ → BitVec (ℓ_in κ) → PMF (BitVec (ℓ_out κ))) (real : Bool) :=
    send (unary (ℓ_in κ))
    send (unary (ℓ_out κ))
    k ← $ BitVec κ
    hd ← HGen k
    send hd
    var T : BitVec (ℓ_in κ) ⇀ BitVec (ℓ_out κ) := ∅
    oracle Gen (k' : BitVec κ) := HGen k'
    oracle Eval (h : BitVec κ, x : BitVec (ℓ_in κ)) :=
      if real || h != hd then HEval h x
      else match T x with
        | some y => y
        | none => y ← choose hd x; T x := y; y

  property Ideal := Adv[Permutation] = 0
  -- Uniform programming gives an independent random function. Other choices require
  -- a separate argument about the joint distribution of the adversary's view.
  property HiddenHandleSecurity :=
    DecisionHard (HiddenHandle (fun _ _ ↦ uniform (BitVec (ℓ_out κ)))) at t

end SigabaNeo.Foundations
