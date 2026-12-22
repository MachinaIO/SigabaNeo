import SigabaNeoDSL

/-!
# Pseudorandom oracle with a hidden key

The public interface follows Jain, Lin, Luo and Wichs, Definitions 4–5, and Diamond iO²,
§3.5, Definition 4. Here any keyed function can be specified. Pseudorandomness is a
property of the resulting experiment at the requested security target.

`Correct` fixes one uniform permutation for both public operations. In particular
`HEval (HGen k) x` returns `H κ k x` by `π.symm_apply_apply`. Only the reference
oracle uses the inverse. Before any queries, a handle alone has the same distribution
for every fixed key under the uniform choice of π.

`PseudorandomWhenKeyHidden` gives the distinguisher a handle for a fresh uniform key.
It must reproduce any auxiliary input from its own resources and the public interface.
The game supplies neither the key nor a way to program the challenge.

`Programmable` describes an independent simulation table. Even with access to that table,
a caller holding k still gets H κ k x from ordinary evaluation at HGen k. Using programmed
answers in a simulation requires a separate argument about the entire observable view.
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

/-- A keyed function behind a random permutation of the keys, with a separate private
random function for simulation. Only evaluation and table operations incur a hash charge. -/
sigaba oracle PseudorandomOracle where
  slots
    ℓ_in : ℕ → ℕ
    ℓ_out : ℕ → ℕ
    H : (κ : ℕ) → BitVec κ → BitVec (ℓ_in κ) → BitVec (ℓ_out κ)
    t : Growth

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
        | some (hd, x) => if real then HEval hd x else H κ (π.symm hd) x
        | none => if real then (Call.oracle 1 w : Call Bits) else ([] : Bits)

  -- Only the challenger's handle can switch to a fresh random function. Gen accepts
  -- every guess, including the sampled key. No guess disqualifies the distinguisher.
  game RealOrRandomWithHiddenKey (real : Bool) :=
    send (unary (ℓ_in κ))
    send (unary (ℓ_out κ))
    k ← $ BitVec κ
    hd ← HGen k
    send hd
    oracle Gen (k' : BitVec κ) := HGen k'
    oracle Eval (h : BitVec κ, x : BitVec (ℓ_in κ)) :=
      if real || h != hd then HEval h x else Hash x

  -- The tester can interleave public calls with arbitrary private reads and writes.
  -- On the reference side only Gen and Eval touch the public oracle's history.
  game LazyProgrammable (real : Bool) :=
    var T : BitVec (ℓ_in κ) ⇀ BitVec (ℓ_out κ) := ∅
    oracle Gen (w : Bits) := (Call.oracle 0 w : Call Bits)
    oracle Eval (w : Bits) := (Call.oracle 1 w : Call Bits)
    oracle R (w : Bits) :=
      match (fromBits w : Option (BitVec (ℓ_in κ))) with
        | none => if real then (Call.oracle 2 w : Call Bits) else ([] : Bits)
        | some x =>
          if real then Hash x
          else match T x with
            | some y => y
            | none => y ← $ BitVec (ℓ_out κ); T x := y; y
    oracle P (w : Bits) :=
      match (fromBits w : Option (BitVec (ℓ_in κ) × BitVec (ℓ_out κ))) with
        | none => if real then (Call.oracle 3 w : Call Bits) else ([] : Bits)
        | some (x, y) =>
          if real then Program x y
          else if (T x).isSome then false
          else T x := y; true

  property Correct := Adv[Permutation] = 0
  property PseudorandomWhenKeyHidden := DecisionHard RealOrRandomWithHiddenKey at t
  property Programmable := Adv[LazyProgrammable] = 0

end SigabaNeo.Foundations
