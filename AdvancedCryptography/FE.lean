import FE.Params

/-!
# Functional encryption

**Slots.** At each security index, a problem fixes the message space `Msg`, the output
space `Out` and a class `Func ⊆ Msg → Out`. The class supplies the encoded descriptions
passed to `keyGen` and `dec` and their meaning. Keys and ciphertexts are bit strings.
The slot `publicKey : Bool` selects public-key FE (`true`) or secret-key FE (`false`).
Only public-key FE gives the encryption key `ek` to the adversary. In both modes the
challenger encrypts with `ek` and issues functional keys using the master secret `msk`.

The problem independently fixes `pre` and `post` for key requests before and after the
challenge. Use `.zero` to forbid requests or `.apriori q` to give the limit to the scheme.
For collusion resistance without an a priori limit supplied to the scheme, use `.growth t`.
The game can allow polynomially many queries or queries up to a target such as `growth(2 ^ κ)`.

**Given.** Every algorithm receives the unary tuple `(κ, Qpre, Qpost)`. Each Q is the
corresponding a priori limit at κ, or zero for all other policies.

**Requirements.**

1. `correctness t`: for every adversary-chosen message `x` and description `f`, decryption
   differs from `f x` with probability at most `1 / t` over setup, key generation and encryption.
2. `indistinguishability t`: adaptive single-challenge security following the
   Boneh–Sahai–Waters (2011) agreement condition. The adversary receives the public
   parameters paired with `ek` in public-key mode or the empty word in secret-key mode.
   It chooses two messages and receives an encryption of one. There is no separate
   encryption oracle. Every function queried before or after the challenge
   must agree on the pair. Each request counts against its own phase's limit, including
   repeated requests. `DecisionHard` relates squared distinguishing advantage to cost.
3. `sublinearCompactness γ d`: following the sublinear dependence on function size in
   BV15, AJ15 and KNT17, one constant bounds both encryption cost (including oracle
   charges) and every possible ciphertext length by
   `c · (κ + Qpre + Qpost + |bits x| + 1)^d · (S + 1)^γ`.
   Encryption receives no function, so `S` is the maximum encoded description length
   (`bitWidth Func`) for a bounded class at that index. The problem can fix `0 ≤ γ < 1`
   and the polynomial overhead degree `d` so the overhead preserves savings even for
   polynomially growing classes.
-/

namespace SigabaNeo.Primitives

open SigabaNeo SigabaNeo.DSL

/-- Adaptive, single-challenge functional encryption with sublinear encryption costs. -/
sigaba primitive FE where
  slots
    publicKey : Bool
    pre : FE.QueryBound
    post : FE.QueryBound

  types
    Msg Out
    Func ⊆ Msg → Out

  given (unary κ, unary (pre.aprioriCount κ), unary (post.aprioriCount κ))

  algorithms
    setup  ()                                → (ek : Bits, msk : Bits) randomized
    enc    (ek : Bits, x : Msg)              → (ct : Bits)             randomized
    keyGen (msk : Bits, f : Func)            → (fsk : Bits)            randomized
    dec    (fsk : Bits, f : Func, ct : Bits) → (y : Out)

  game DecryptionError :=
    ((x : Msg), (f : Func)) ← receive
    (ek, msk) ← setup
    fsk ← keyGen msk f
    ct ← enc ek x
    y ← dec fsk f ct
    return y ≠ f x

  game Indistinguishability (b : Bool) :=
    (ek, msk) ← setup
    send (if publicKey then ek else ([] : Bits))
    -- A reference to KeyGenO.queries in another oracle currently captures the log
    -- at declaration time. Keep the issued descriptions in shared game state.
    var issued : List Func := []
    var chal : Option (Msg × Msg) := none
    var preCount : ℕ := 0
    var postCount : ℕ := 0
    oracle KeyGenO (f : Func) :=
      if Option.isNone chal then
        require pre.Allows κ preCount;
        preCount := preCount + 1;
        issued := f :: issued;
        keyGen msk f
      else
        require post.Allows κ postCount ∧ ∀ p ∈ chal, f p.1 = f p.2;
        postCount := postCount + 1;
        keyGen msk f
    oracle Challenge (x₀ : Msg, x₁ : Msg) once :=
      require ∀ f ∈ issued, f x₀ = f x₁;
      chal := some (x₀, x₁);
      enc ek (if b then x₁ else x₀)

  requirement correctness (t : Size .bound) := Pr[DecryptionError] ≤ 1 / t
  requirement indistinguishability (t : Size .bound) := DecisionHard Indistinguishability at t

  -- Rebind κ inside the existential so the DSL indexes Msg and Func at the same
  -- index as the explicit calls. One constant covers all indices and all outcomes.
  requirement sublinearCompactness (γ : Set.Ico (0 : ℝ) 1) (d : ℕ) :=
    ∃ c : ℕ, ∀ (κ : ℕ) (x : Msg),
      let bound := (c : ℝ) *
        ((κ : ℝ) + pre.aprioriCount κ + post.aprioriCount κ + (bits x).length + 1) ^ d *
          ((bitWidth Func : ℝ) + 1) ^ γ.val
      let pw := FE.paramsWord pre post κ
      let E := Ext.of sgbO (sgbI κ)
      let keys : Call (Bits × Bits) := Call.ofImpl (sgbImpl κ) .setup pw []
      (((sgbImpl κ).program .enc).costWith (Oracle.queryCost sgbO κ) : ℝ) ≤ bound ∧
        ∀ ek msk log, ([ek, msk], log) ∈ (keys.run E []).support →
          let encrypt : Call Bits := Call.ofImpl (sgbImpl κ) .enc pw [ek, bits x]
          ∀ ct log', ([ct], log') ∈ (encrypt.run E log).support → (ct.length : ℝ) ≤ bound

end SigabaNeo.Primitives
