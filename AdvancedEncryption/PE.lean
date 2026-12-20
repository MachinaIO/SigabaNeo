import SigabaNeoDSL

/-!
# Predicate encryption (weakly attribute-hiding)

Predicate encryption as a Sigaba Neo primitive, written in the definition language
(docs/DSL.md) and independent of any implementation. It follows Section 3.2 of
Brakerski–Tsabary–Vaikuntanathan–Wee, *Private Constrained PRFs (and more) from LWE* (ePrint
2017/795), made concrete in the way of the Sigaba Neo model. Correctness uses the pointwise failure
bound `2^{-κ}`; attribute hiding is indistinguishability of a real and a simulated challenge at a
growth target.

**Universes.** A `Universe` is the paper's attribute universe `X` and message space `M`, with the
encodings of their elements as bit strings, the predicates the scheme must support (`Req`, each a
relation `req r x`: "`r` is authorized for `x`"), and the description given to the algorithms. The
universes are fixed outside the primitive: `PredicateEncryption U p target` is the primitive for
the universes `U n` and the parameters `p n`.

**Predicates are the implementation's.** How a predicate is represented (a circuit, a branching
program, …) is not fixed: a predicate `C` is any word, and the implementation gives it its meaning
by the deterministic algorithm `eval(C, x)`, whose output `true` means "`C` is authorized for `x`"
(`Authorized`; the paper's `C(x) = 0`). Correctness and attribute hiding hold for all of the
implementation's predicates, which must contain the required ones (`expressiveness`).

**Parameters.** `λ` (`secBits`), the correctness failure target `κ` (`corrBits`), and the numbers
of runs the cost assumes: `q` encryptions and decryptions (`runs`) and `q_k` key generations
(`keyRuns`). Every algorithm receives `(1^λ, 1^κ, desc)` first.

**Requirements.**

1. `correctness`: for every `x`, every `C` authorized for `x` and every `μ` (chosen by the
   adversary), decryption fails with probability at most `2^{-κ}` over the coins of `setup`,
   `keyGen`, `enc`.
2. `attributeHiding` (Definition 3.3): there is a simulator family such that no adversary tells
   the real challenge `enc(mpk, x, μ)` from the simulated `Sim(mpk)` better than the growth target
   allows. The adversary chooses `x` first and gets `mpk`; it may then ask for keys of predicates
   not authorized for `x` (asking for an authorized one makes it inadmissible) and, once, for the
   challenge on a message `μ` of its choice. Its final output is its guess.
3. `expressiveness`: every required predicate `r` is some `C`: `C` is authorized for exactly the
   `x` with `req r x`.

Correctness and attribute hiding together make `eval` the meaning the scheme actually has: a key
for `C` decrypts the attributes `C` is authorized for (correctness), and no others, since a key
that decrypted an unauthorized attribute would be an admissible key query that recovers `μ`.

**Cost.** The table's run counts: one `setup`, `q_k` runs of `keyGen` and `q` runs each of `enc`
and `dec`, each at its worst case, plus the description length of each machine run at least once.
`eval` only gives predicates their meaning and is not counted.
-/

namespace AdvancedEncryption

open SigabaNeo SigabaNeo.DSL

namespace PE

/-- The attribute universe `X` and message space `M` with the encodings of their elements, the
predicates the scheme must support, and the description given to the algorithms. -/
structure Universe where
  /-- The attribute universe `X`. -/
  Attr : Type
  /-- The message space `M`. -/
  Msg : Type
  /-- The encoding of attributes. -/
  encAttr : Attr ↪ List Bool
  /-- The encoding of messages. -/
  encMsg : Msg ↪ List Bool
  /-- The required predicates. -/
  Req : Type
  /-- `req r x`: the required predicate `r` is authorized for `x`. -/
  req : Req → Attr → Prop
  /-- The description given to the algorithms. -/
  desc : List Bool

instance (U : Universe) : Encoding U.Attr := ⟨U.encAttr⟩
instance (U : Universe) : Encoding U.Msg := ⟨U.encMsg⟩

/-- The parameters of predicate encryption. -/
structure Params where
  /-- `λ`: the bits of security of attribute hiding. -/
  secBits : ℕ
  /-- `κ`: decryption fails with probability at most `2^{-κ}`. -/
  corrBits : ℕ
  /-- `q`: the number of runs of `enc` and of `dec` the cost assumes. -/
  runs : ℕ
  /-- `q_k`: the number of runs of `keyGen` the cost assumes. -/
  keyRuns : ℕ

/-- `1^k`. -/
def unary (k : ℕ) : List Bool := List.replicate k true

end PE

open PE in
/-- Predicate encryption for the universes `U`, at the parameters `p`, with attribute hiding at
`target`. -/
sigaba primitive PredicateEncryption (U : ℕ → Universe) (p : ℕ → Params) (target : Growth) where
  given (unary p.secBits, unary p.corrBits, U.desc)

  algorithms
    setup  ()                                  → (mpk, msk : Word)  random  × 1
    enc    (mpk : Word, x : U.Attr, μ : U.Msg) → (ct : Word)        random  × p.runs
    keyGen (msk : Word, C : Word)              → (sk : Word)        random  × p.keyRuns
    dec    (sk : Word, C : Word, ct : Word)    → (μ : U.Msg)                × p.runs
    eval   (C : Word, x : U.Attr)              → (b : Bool)                 × 0

  def Authorized (C : Word) (x : U.Attr) := eval C x returns true

  requirement correctness : Pr[wins] ≤ 2 ^ (-(p.corrBits : ℤ)) :=
    (x, C, μ) ← receive
    require Authorized C x
    (mpk, msk) ← setup
    sk ← keyGen msk C
    ct ← enc mpk x μ
    μ' ← dec sk C ct
    wins if μ' ≠ μ

  requirement attributeHiding : indistinguishable at target :=
    simulator Sim (mpk : Word) → (ct : Word)
    x ← receive
    (mpk, msk) ← setup
    send mpk
    oracle KeyGen (C : Word) := require ¬ Authorized C x; keyGen msk C
    oracle Challenge (μ : U.Msg) once := if real then enc mpk x μ else Sim mpk

  requirement expressiveness := ∀ r, ∃ C, ∀ x, Authorized C x ↔ U.req r x

end AdvancedEncryption
