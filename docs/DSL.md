# SigabaNeoDSL: primitives, problems, submissions and oracles

Status: **implemented** (`SigabaNeoDSL/`, the trusted-core changes of §13, `SigabaNeoStd`).
§15 lists where the implementation differs from the agreed design and what is not ported yet.
Examples that compile: `SigabaNeoDSL/Tests/Examples.lean`, `SigabaNeoStd/Foundations/`
(`Cipher`, `UHF`, `RandomOracle`, `StrongPRF`, `PseudorandomOracle`, `IdealObfuscation`,
`KeyAgreement`), `SigabaNeoStd/Lattices/`.

## 0. Goal

Humans review the **meaning** of every primitive, problem, assumption and oracle: the kernel
checks that proofs match statements, not that statements say what was intended. The DSL makes the
reviewed text read like a paper definition. Channels, oracle state, ε and filters, quantifier
order, decoding and cost bookkeeping are fixed once by the DSL's semantics and never written in a
definition.

The design rests on three separations:

* **Game versus claim.** A `game` describes an interaction with an adversary. A `requirement`
  states a claim about games (a probability bound, indistinguishability at a growth, …). A game
  never says what is claimed about it, and a claim never describes an interaction.
* **Primitive, problem, submission.** A primitive declares which slots exist (types,
  algorithms, games, requirements). A problem is a **partially filled submission**: it fills
  some slots and leaves the rest as typed holes. A submission fills every hole. All three are
  one kind of object at different stages of completion.
* **Proved versus defined.** A primitive's requirements are proved for each submission. An
  oracle declaration defines the permissible implementations through `Holds`. An assumption's hardness is **claimed** and may be
  attacked by cryptanalysis.

Non-goals: no external code generator; no ranking of submissions inside Lean (§10.4).

## 1. Kinds of declarations

| Kind | Command | Contents | Status of its statements |
| --- | --- | --- | --- |
| Primitive | `sigaba primitive` | types, algorithms, games, requirements | proved per submission |
| Problem | `sigaba problem` | a primitive with some slots filled and the others left as holes | reviewed by humans |
| Submission | `sigaba submission` | a problem with every hole filled | reviewed by humans, except the proof |
| Oracle | `sigaba oracle` | optional state, algorithms, costs, properties | `Holds` specifies the allowed families |
| Assumption | `sigaba assumption`, `sigaba register` | a game without algorithms or oracles, a claimed strength | claimed; attackable |

A problem lists the assumptions and oracles submissions may use. A submission chooses
among them. A primitive can specify a required channel layout for a mediated game (§7.3).
Assumptions have no oracle access (§10.2).

## 2. Basic vocabulary

### 2.1 Bits

Algorithms and adversaries are Turing machines, so everything exchanged is a bit string, of type
`Bits` (`List Bool`). A type `α` with an instance `HasBits α` has an injective `bits : α → Bits`
and its partial inverse `fromBits : Bits → Option α`. Authors write typed values; the DSL inserts
`bits` and `fromBits` at every boundary (`send`, `receive`, algorithm and oracle calls).

Instances: `Bits` (itself), `Unit`, `Bool`, `ℕ` (binary), `Unary` (§2.4), `Fin k`, `ZMod q`
(`[NeZero q]`), `BitVec k`; products, `List`, `Option`, `Fin k → α`, `Matrix (Fin m) (Fin k) α`
(products, lists and functions through the core's `encodeTuple`).

### 2.2 The security parameter `κ`

Every primitive, oracle and assumption is a family indexed by the security parameter `κ`
(`λ` is reserved by Lean). Inside a block, `κ` is bound; a binder of type `ℕ → _` may be applied
to it explicitly (`Q κ`).

### 2.3 Growth literals

| Literal | Meaning |
| --- | --- |
| `growth(2 ^ κ)` | `2^κ` |
| `growth(2 ^ (c * κ))` | `2^{cκ}` |
| `growth(2 ^ (c * κ ^ d * log κ ^ e))` | `2^{c·κ^d·log^e κ}` |
| `growth(κ ^ a)` | `κ^a` |

Each is the core's `Growth ⟨c, d, e⟩`; coefficients are rational literals (`0.292`, `1/2`),
side conditions are discharged by `norm_num`. A `Growth` is asymptotic: the claims that use it
(§5) hold for every coefficient slack `ε > 0` on all large `κ`.

### 2.4 Size parameters

A size parameter other than `κ` (the collusion bound of bounded-collusion FE, a number of users,
…) is passed to algorithms as an argument of type `Unary`, whose bits are `1^q`, so that an
algorithm's input length, and so its cost, accounts for it. The same value is a game argument and
is fixed by the problem (§6, §9.3). Sizes built into types (`Fin κ → Byte`) are fixed by the
problem as types.

### 2.5 Machines and their cost

Algorithms, adversaries and existentially quantified machines (simulators, extractors) are
explicit probabilistic Turing machines with a fixed clock `time` (a worst-case step bound
independent of the input) and optional oracle channels. The cost of a machine is

```
cost = time + descLen + oracleCost
```

where `descLen` is the length of its transition table and `oracleCost` is the worst case, over
all inputs and runs, of the sum of the cost functions (§7.2) of its queries to the oracles a
submission uses. The clock bounds the number and length of queries, so this maximum is finite.

## 3. Primitives

### 3.1 Example: predicate encryption

```lean
/-- Predicate encryption (BTVW17, Section 3.2). -/
sigaba primitive PredicateEncryption where
  types
    MPK MSK SK CT Attr Msg
    Pred ⊆ Attr → Bool

  given (unary κ)

  algorithms
    Setup  ()                             → (mpk : MPK, msk : MSK)  randomized
    KeyGen (msk : MSK, C : Pred)          → (sk : SK)               randomized
    Enc    (mpk : MPK, x : Attr, μ : Msg) → (ct : CT)               randomized
    Dec    (sk : SK, C : Pred, ct : CT)   → (μ : Msg)

  game DecryptionError :=
    ((x : Attr), (C : Pred), (μ : Msg)) ← receive
    require C x
    (mpk, msk) ← Setup
    sk ← KeyGen msk C
    ct ← Enc mpk x μ
    μ' ← Dec sk C ct
    return μ' ≠ μ

  game AttributeHiding (Sim : (mpk : MPK) → (ct : CT)) (isReal : Bool) :=
    (x : Attr) ← receive
    (mpk, msk) ← Setup
    send mpk
    oracle KeyGenO (C : Pred) := require ¬ C x; KeyGen msk C
    oracle Challenge (μ : Msg) once := if isReal then Enc mpk x μ else Sim mpk

  requirement Correct (t : Growth) := Pr[DecryptionError] ≤ 1 / t
  requirement Hiding  (t : Growth) := ∃ Sim, DecisionHard (AttributeHiding Sim) at t
```

### 3.2 Example: bounded-collusion functional encryption

```lean
sigaba primitive BoundedCollusionFE where
  types
    MPK MSK SK CT Input Output
    Func ⊆ Input → Output

  given (unary κ)

  algorithms
    Setup  (q : Unary)                  → (mpk : MPK, msk : MSK)  randomized
    KeyGen (msk : MSK, f : Func)        → (sk : SK)               randomized
    Enc    (mpk : MPK, x : Input)       → (ct : CT)               randomized
    Dec    (sk : SK, f : Func, ct : CT) → (y : Output)

  game Security (Q : ℕ → ℕ) (Sim : …) (isReal : Bool) :=
    (mpk, msk) ← Setup (unary (Q κ))
    send mpk
    oracle KeyGenO (f : Func) limit (Q κ) := KeyGen msk f
    …

  requirement Secure (Q : ℕ → ℕ) (t : Growth) :=
    ∃ Sim, DecisionHard (Security Q Sim) at t
```

The bound `Q` is passed to `Setup` in unary and limits the key queries; both uses are the same
expression in the game, so a reviewer sees that they agree. The adversary cannot choose `Q`: it
is a game argument, fixed through the requirement by the problem.

### 3.3 `types`

* `A B C` declares type slots. Who fills a slot is not the primitive's business: the problem
  fixes some (`Attr`, `Msg`), the submission the rest (`MPK`, `SK`, …) (§8).
* `Name := T` fixes a type in the primitive itself (`T` has `HasBits`, may mention `κ`).
* `Pred ⊆ Attr → Bool` declares a **function-class slot**: it is filled by a value of the DSL
  type

  ```lean
  /-- A class of functions `X → Y`, given by descriptions. -/
  structure FunctionClass (X Y : Type) where
    Desc : Type            -- descriptions (inputs of algorithms)
    [bits : HasBits Desc]
    eval : Desc → X → Y    -- what each description means
  ```

  In scripts, a value `C : Pred` is a description (a `Desc`), and `C x` is `eval C x`. Algorithms
  receive the bits of the description. Elements are descriptions, not Lean functions, because
  algorithms take them as input (they need bits, and their cost depends on the length of the
  description) and Lean functions are neither encodable nor computable in general. A class is an
  ordinary named Lean definition with a doc comment (§8.1), so its meaning is reviewed in one
  place and can be reused by several problems. The general form is `F ⊆ X → Y`.
* Every value of a type slot is, semantically, a bit string read at the slot's type. A slot the
  submission leaves unspecified is `Bits`. An algorithm output that does not decode at its type is
  a **fault**, counted in the adversary's favour (§4.2); a value received from the adversary that
  does not decode is ignored (§4.2).
* The DSL's type checker enforces the data flow between algorithms: passing an `MSK` where `Dec`
  expects an `SK` is a type error, since slots are distinct types. (`send` accepts any type, so
  what is given to the adversary is read from the script.)
* Whether an input type has unbounded length is the problem author's responsibility: a machine
  with a fixed clock cannot read an arbitrarily long input, and the DSL does not check this.

### 3.4 `given`

`given t` is the tuple every algorithm receives first and the adversary receives as its input:
`encodeTuple [bits a, bits b, …]` for a tuple `(a, b, …)`, `bits t` otherwise. Usually
`given (unary κ)`.

### 3.5 `algorithms`

One row per algorithm: `Name (inputs) → (outputs) [randomized]`. Without `randomized` the
algorithm must be deterministic (when it queries oracles: deterministic given the oracle answers).
In scripts, `Name a b …` is a call whose output is read as the tuple of the declared output types.

There is **no cost line**: the primitive does not say how the algorithms' costs combine. Each
submission claims a cost per algorithm (§9.2).

### 3.6 `def`

`def f (binders) := e` is a local definition, usable in games and requirements. `c returns v`
states that the deterministic call `c` returns `v`.

### 3.7 `game`

`game Name (arguments) := script` declares a game (§4). Arguments may be:

* values (`Q : ℕ → ℕ`, `δ : ℝ`, `b : Bool`), usable anywhere in the script;
* **machines**, written as a signature `(Sim : (mpk : MPK) → (ct : CT))`; `Sim a` is then a call
  like an algorithm call (it runs on `given` and the bits of its arguments, and may be
  randomized).

There are two kinds of games:

* An **event game** ends with `return P`: the game's value is the event `P`. Games are named after
  their event (`DecryptionError`, `Forgery`).
* A **distinguishing game** is a game whose only remaining argument is a `Bool` (after its other
  arguments are applied: `AttributeHiding Sim : Bool → game`) and which does not end with
  `return`. The adversary's final output is its guess, `[true]` meaning "the argument is `true`".

The DSL gives no name a meaning: a distinguishing game's `Bool` argument is an ordinary argument
named by the author (`isReal` in the examples). Only the claims of §5.1 (`Adv`, `DecisionHard`)
treat a game of type `Bool → game` specially, by running it on both values.

### 3.8 `requirement`

`requirement Name (arguments) := claim` states a claim (§5). Its arguments (targets, error
bounds, size parameters) are fixed by the problem or left as holes (§8). A requirement may also be
a plain Lean proposition, required at every `κ`.

## 4. Scripts

### 4.1 Statements

One statement per line (or separated by `;`). The primitive's types, algorithms, `def`s, the
game's arguments and `κ` are in scope.

| Statement | Meaning |
| --- | --- |
| `p ← $ T` | uniform over the finite type `T` |
| `p ← e` | draw from a law `e : PMF β`, or run a call (algorithm, machine argument, oracle algorithm) |
| `p ← iid D k` | `k` independent draws from `D` |
| `p ← receive` | the adversary's next message, read at the type of `p` |
| `p ← O e` | the challenger queries the game oracle `O` on `e` (§4.3) |
| `p ← each (j : Fin m), O e` | `m` such queries, `j = 0, …, m-1` in order; `p : Fin m → answer type` |
| `let x := e` | local definition |
| `var x : T := e` | a game variable, initially `e` (§4.3) |
| `x := e`, `x a := e` | assignment to a game variable (`x a := e` updates a partial map `x : A ⇀ B` at `a`) |
| `send e` | give `e` to the adversary |
| `require P` | admissibility condition (§4.4) |
| `return P` | ends an event game with the event `P` |
| `oracle O (x : T) … [memo] [limit q] [once] := body` | from here on the adversary may query `O` (§4.3) |
| `close O` | `O` stops answering the adversary |

`p` is a name, a typed name `(x : T)` or a tuple pattern `(a, b, c)` (whose components may be
typed: `((x : Attr), (C : Pred))`). Type annotations are optional: an unannotated name gets the
type its uses force (`x` passed as `Enc`'s `Attr` is an `Attr`). Lean elaborates in order, so a
name applied as a function before anything fixes its type (`require C x` right after
`(x, C) ← receive`) needs an annotation. There are no loops.

### 4.2 Interaction

The adversary is one machine. Its channels are, in order: `0` for messages, then one per
algorithm of the oracles the submission uses (§7; a private algorithm answers the adversary `[]`),
then one per game oracle (declaration order).

* **Input.** `given` if the script sends nothing before its first `receive`, otherwise
  `encodeTuple (given :: words sent before the first receive)`.
* **Messages.** A word written on channel 0 becomes the value of the pending `receive`; the script
  runs to its next `receive` (or its end) and the reply is the word sent in between (their tuple if
  several). After the end, channel 0 answers `[]`.
* **Final output.** When the adversary halts, its output is the value of the pending `receive`, if
  any; later `receive`s get the empty word. A search for an answer is "`ans ← receive`; `return …`".
* **The adversary's decoding failures.** A message that does not decode is answered with `[]`, and
  the `receive` keeps waiting. A final output that does not decode loses (the event is false; in a
  distinguishing game, the guess is `false`).
* **Faults.** An honest output that does not decode at its declared type counts for the
  adversary: the event holds in an event game, the guess is correct in a distinguishing game.

### 4.3 Game oracles

Game oracles are services the challenger offers the adversary inside one game. They are unrelated
to the oracles of §7.

```lean
oracle SignO (m : Msg) := Sign sk m
oracle KeyGenO (C : Pred) := require ¬ C x; KeyGen msk C
oracle F (s : Bits) memo limit (2 ^ κ) := h ← $ BitVec ℓ; h
```

* **A query** decodes its arguments (several arguments form one tuple; on failure: answer `[]`,
  record nothing), runs the body (statements separated by `;`, ending with the answer: a value, a
  law or a call), records the query and its answer, and answers.
* **Logs.** After its declaration (and in its own body), `O.queries`, `O.log` (with answers) and
  `O.count` read the adversary's queries so far.
* **Game variables.** `var x : T := e` declares a variable of the game, visible in every later
  statement and in every later oracle body. Oracle bodies and the script may assign it
  (`x := e`; for a partial map `x : A ⇀ B`, `x a := e` sets the value at `a`). The variables are
  part of the game's state and shared by its game oracles. A direct declaration has
  its own state (§7.1). An assignment in an oracle body takes effect for every later query and statement.
* **Modifiers.**

  | Modifier | Meaning |
  | --- | --- |
  | `memo` | a repeated query gets the recorded answer, and the body is not run (lazy sampling); the record includes the challenger's queries |
  | `limit q` | the `(q+1)`-th query of the adversary fails a `require`: such adversaries are not admissible. `q` may mention `κ` and game arguments (`limit (Q κ)`) |
  | `once` | only the first query is answered; later ones get `[]` and are not recorded |
  | none | unlimited; the adversary's cost bounds the number of queries (each costs at least one step) |

  Without a modifier, an adversary of cost `c` may make up to `c` queries. Against a target
  `growth(2 ^ κ)` that is about `2^κ` queries, more than "polynomially many". A proof whose loss
  grows with the number of queries (a hybrid argument) may need a bound: the problem then fixes
  one with `limit (Q κ)`.
* **The challenger's queries** (`p ← O e`, `each`) run the same body, are read at the oracle's
  answer type, are not in the logs, do not count towards `limit`, and are answered after `close`.
* **Cost.** Game oracles are not charged to the adversary beyond the step of the query.

### 4.4 Admissibility

`require P` restricts the adversaries a claim speaks about: an adversary is **admissible** if,
with probability `1` (for both values of a distinguishing game's `Bool`), no `require` it reaches fails. Claims
quantify over admissible adversaries; in the asymptotic forms an inadmissible adversary has gain
`0`. A failing `require` in the script ends the game (the event is false; the guess is `false`), so later algorithms
never run on excluded inputs. A failing `require` in an oracle body only records the failure.

## 5. Claims

### 5.1 Forms

`G` is an event game; `G'` is a distinguishing game, of type `Bool → game` (for example
`AttributeHiding Sim`). Two quantities are defined for an
adversary `A`:

* `Pr[G]`: the probability that `G`, run against `A`, returns `true`;
* `Adv[G']`: `|Pr[A outputs true ∣ G' true] − Pr[A outputs true ∣ G' false]|`. `Adv` **supplies
  the `Bool`**: it runs `G' true` and `G' false` and compares. `G'` must have type `Bool → game`
  (otherwise it is a type error); `Adv[fun b => G b]` is the same quantity with the binder
  visible.

Claims state inequalities on these quantities, for every admissible adversary `A`:

| Claim | Meaning |
| --- | --- |
| `Pr[G] ≤ ε` | at every `κ`, `Pr[G] ≤ ε` (`ε : ℝ`, may mention `κ`) |
| `Pr[G] ≤ 1 / t` | for every `ε > 0`, on all large `κ`: `Pr[G] ≤ 2^{-(c-ε)·κ^d·log^e κ}` (`t : Growth`) |
| `Adv[G'] ≤ ε` | at every `κ`, `Adv[G'] ≤ ε`; `Adv[G'] = 0` is perfect indistinguishability |
| `cost ≳ t · Pr[G]` | the adversary's cost is at least `t` times its success probability, asymptotically |
| `cost ≳ t · Adv[G']²` | the adversary's cost is at least `t` times its squared advantage, asymptotically |
| `∃ M, claim` | there is a family of machines `M` such that the claim holds (§5.2) |

The two computational forms have shorthands, one for search problems and one for decision
problems:

| Shorthand | Stands for |
| --- | --- |
| `SearchHard G at t` | `cost ≳ t · Pr[G]` |
| `DecisionHard G' at t` | `cost ≳ t · Adv[G']²` |

The shorthand names the kind of problem. Decision problems use squared advantage in both
forms. `#sigaba_show` displays the original declaration.

* `cost ≳ t · g` is the core's `HardGame`: for every `ε > 0`, on all large `κ`, every admissible
  `A` has `2^{(c−ε)·κ^d·log^e κ} · g ≤ cost A`. The ε/filter structure exists only there. In the
  asymptotic forms an inadmissible adversary has gain `0`.
* Statistical requirements quantify over machines of any cost. Statistical oracle properties
  quantify over all strategies (§7.2).
* `cost` includes the adversary's queries to the submission's oracles (§2.5). Probabilities
  include the oracles' randomness.
* `Pr[G] ≤ 1 / t` uses the same `Growth` and the same slack as the security targets, so
  `growth(2 ^ κ)` means "about `2^κ`" for both correctness and security. It is an asymptotic
  claim; an exact bound at every `κ` is written `Pr[G] ≤ ε`.

### 5.2 Existential machines

`∃ Sim, claim` means: there is a family `Sim : ℕ → Machine`, chosen **before** `ε` and before the
adversary, such that the claim holds with `Sim κ` at index `κ`. The machine's signature is the one
declared by the game argument it instantiates. Simulators, extractors and other existentially
quantified machines are therefore not a language concept: they are machine arguments of games,
quantified in claims.

**Rule for oracles.** Existentially quantified machines may call the public and the **private**
algorithms of the submission's oracles (§7); universally quantified adversaries call only the
public ones. This is how a programmable random oracle is used by a simulator.

Open question (§14): a bound on the cost of existential machines.

### 5.3 Correctness

Correctness is an event game in which the adversary chooses the inputs (`DecryptionError` in
§3.1), with the claim `Pr[G] ≤ …`.
Sending something before the first `receive` (for example `mpk`) states adaptive correctness, and
the difference is visible in the script. `PrWinsLe.of_forall_inputs` reduces a closed script
after a `receive` to each input separately.

### 5.4 Prover lemmas

As in [DSL.md](DSL.md) §4.4: `PrWinsLe.of_forall_inputs`, `PrWinsLe.of_two_rounds`,
`winProb_le_of_mixture`, `run_recv_congr`, `run_recv_final`, `advantage_eq_zero`,
`IndistAt.of_advantage_eq_zero`, `IndistAt.of_prGuessLe_zero`, and the unfolding and closedness
lemmas. New: lemmas for `Pr[G] ≤ 1 / t` from an exact bound, and for claims under `∃`.

## 6. What a problem fixes, and how

A problem (§8) fixes:

* the type slots that define what is being asked (`Attr`, `Msg`, the function class `Pred`);
* the requirement arguments: targets `t`, correctness bounds, size parameters such as `Q`;
* the assumptions and oracles a submission may use.

These are fixed by the problem, not chosen by submissions, because a submission that could choose
them could make its task trivial (a small predicate class, `Q = 0`, a low target).

## 7. Oracles

### 7.1 A random oracle with one shared table

```lean
sigaba oracle RandomOracle (ℓ : ℕ → ℕ) where
  state
    T : Bits ⇀ BitVec (ℓ κ) := ∅

  public algorithm Hash (x : Bits) : BitVec (ℓ κ) :=
    match T x with
    | some y => y
    | none =>
      y ← $ BitVec (ℓ κ)
      T x := y
      y

  private algorithm Program (x : Bits, y : BitVec (ℓ κ)) : Bool :=
    if (T x).isSome then false
    else T x := y; true

  cost
    Hash := κ + |x|
    Program := κ + |x|
```

The first `Hash x` samples a uniform value and stores it. A simulator can call
`Program x y` first to set a particular value. Either operation fixes the answer.
A subsequent write returns `false` and leaves the entry intact. Both algorithms use
the same `T`. This specifies the effect of a write. A proof using the oracle must
still justify the distribution of everything the adversary observes.

### 7.2 Direct and abstract declarations

Use singular `public algorithm` and `private algorithm` to give every algorithm a
body. The optional `state` block declares private fields initialized in order, once
per experiment. An initializer may use earlier fields. The state can contain values
without a `HasBits` instance, such as a permutation.

| Form | Effect |
| --- | --- |
| `v : T := e` | Initialize a field deterministically |
| `v ← $ T` | Draw uniformly from a nonempty finite type |
| `v : T ← D` | Initialize from a law `D : PMF T` |
| `let v := e`, `v ← D`, `v ← $ T` in a body | Bind a local value or draw |
| `v := e`, `T x := y` in a body | Update a field or an entry in a partial map |
| Final expression, `if` or `match` | Return a reply with the current state in each branch |

Use a new line or a semicolon between statements. Arguments, patterns and locals
cannot shadow state fields. Write an explicit result type to use the decoded value
in games. Without the annotation, the body infers a type and games receive its bits.
A product result is one encoded word on the wire and can be unpacked in a typed game.

A single argument occupies its own word. For zero or multiple arguments use
`encodeTuple` on the flat list of argument words. A malformed request to a direct
algorithm replies with the empty word and preserves the state. The polymorphic
argument type `α` accepts any `HasBits` input, available as its bits inside the body.

For an abstract oracle, keep the plural `public algorithms` and `private algorithms`
signature blocks and give the desired properties. For example, the following
declaration allows a family of implementations satisfying the stated target.

```lean
sigaba oracle KeyedHash (t : Growth) where
  public algorithms
    Eval (k : BitVec κ, x : Bits) → (y : BitVec κ)
  cost
    Eval := κ + |x|
  game HiddenKey (real : Bool) :=
    k ← $ BitVec κ
    oracle F (x : Bits) memo := if real then Eval k x else uniform (BitVec κ)
  property Pseudorandom := DecisionHard HiddenKey at t
```

Both forms have the following conventions.

* The public algorithms come first in channel order. The submission and adversary
  can call them. Existential machines can also call the private algorithms.
* A `cost` block gives one charge per algorithm. The length notation `|x|` measures
  the entire incoming word, including tuple framing. A direct declaration may omit
  the whole block for zero extra charge. Machine steps still count.
* A game may call its oracle's algorithms by name. The adversary in that game has
  only the message channel and the declared game oracles. Queries to game oracles
  have no extra charge (§4.3).
* Each `property` adds a condition to `Oracle.Holds`. Statistical properties quantify
  over all strategies. `DecisionHard G at t` and `cost ≳ t · Adv[G]²` quantify over
  adversary machines. Search forms and `Pr[G] ≤ 1 / t` remain primitive requirements.

#### A single hidden handle and online programming

[`PseudorandomOracle`](../SigabaNeoStd/Foundations/PseudorandomOracle.lean) draws one
uniform permutation `π` and starts with an empty table `T`. For any keyed function
`H`, the public algorithms give `HGen(k) = π(k)` and `HEval(h, x) = H κ (π.symm h) x`.
Consequently `HEval(HGen(k), x) = H κ k x` holds even after private writes.
`HGen` has zero additional cost. Each evaluation or write costs `κ + ℓ_in κ`.

In `RealOrRandomWithHiddenKey` the challenger samples a uniform key, sends its
handle `h*` and the public lengths, and accepts every key query. Only ideal evaluation
at `h*` reads `T[x]` through `IdealEval`. A fresh read draws uniformly and records
the value. The distinguisher has no programming channel. `PseudorandomWhenKeyHidden`
requires this experiment to be hard to distinguish from public evaluation at target
`t`. Any reduction must reproduce the entire view, including auxiliary data, from
this interface.

[`IdealObfuscationInPrO`](../SigabaNeoStd/Foundations/IdealObfuscation.lean) requires
a witness that the chosen `H` and target admit a model. The game mediates all
adversary queries, so they cannot bypass the simulation. The simulator gets one
fresh handle `h*`. The adversary receives the challenge obfuscation. The simulator
can include the handle in it. Both branches forward all `HGen` and all evaluations
at other handles to the public PrO.

| Stage in the ideal branch | Information and actions |
| --- | --- |
| Before submission | `S₁(h*, st, x)` sees a target evaluation before the table read. |
| Challenge | `S₂(h*, st, size)` receives the description length and black-box access to the program. It returns the obfuscation and next state. |
| After submission | `S₃(h*, st, x)` sees each target input as it arrives, with the same black-box access. |

All three stages share `st` and the private `IdealEval` and `Program` operations.
At a target query the simulator can call `Program(x, y)` before the game calls
`IdealEval(x)`. The game always returns the table value. Even when the input depends on
the preceding answer, it can be programmed on first use. A repeated point is fixed.

`IdealSecure` requires one choice of simulator machines before the adversary and
covers the entire interaction. The hidden-key property only justifies a switch to
a uniform random function. For example, fixing every visible reply to zero changes
the probability of a zero reply from `2^(-ℓ)` to one for an ℓ-bit output.

### 7.3 Meaning of using an oracle

A direct declaration generates `O.model params κ : StatefulOracle ops σ` with
`init : PMF σ` and `step : Fin ops → Bits → σ → PMF (Bits × σ)`. A stateless body
uses `Unit` as its state. The first condition of `O.Holds I` fixes the family
`I = fun κ ↦ (O.model params κ).toImpl`. Extra properties are additional obligations
on this same family. An abstract declaration imposes only its properties.
A property can rule out all implementations, so check for an inhabitant before
relying on the universal quantifier in `Spec`.

The core's `OracleImpl` consumes a history of queries and replies. `toImpl` replays it
in order, conditioning the hidden state on each observed reply. On a zero-probability
reply the fallback uses the marginal next-state law. Such histories are unreachable in
a run of the model. `StatefulOracle.runWith_toImpl` proves that every adaptive oracle
program using the DSL interpreter with access to all channels has the same output law
as running the state transitions directly from a single initial draw.

When a submission uses an oracle `O`, the machines have one channel per algorithm.
Public callers receive the empty word on private channels. Each requirement holds
for every family satisfying `O.Holds`. The submission's algorithms, adversary and
existential machines share one history in a run. Game-oracle logs are separate.
A primitive can explicitly mediate specific channels via `Call` and `Ext` as in
`IdealObfuscation`. The primitive must specify the expected layout and the problem
must fix the allowed model.

## 8. Problems

### 8.1 Example

```lean
/-- Read-once branching programs of width `S` over `κ` bytes; `F` accepts `x` when it outputs
`false`. -/
def BranchingPrograms (S : ℕ) (hS : 0 < S) (κ : ℕ) : FunctionClass (Fin κ → Byte) Bool where
  Desc := Program S κ
  eval F x := output hS κ F x = false

/-- Read-once branching programs over κ bytes, at 2^κ security. -/
sigaba problem GrowingBranchingPE (S : ℕ) (hS : 0 < S) : PredicateEncryption where
  Attr := Fin κ → Byte
  Msg  := Bool
  Pred := BranchingPrograms S hS κ
  MPK MSK SK CT := ?
  implementation := ?

  Correct.t := growth(2 ^ κ)
  Hiding.t  := growth(2 ^ κ)

  cost Setup KeyGen Enc Dec := ?
  assumptions := ? ⊆ [CircularRingLWE.decision]
  oracles     := ? ⊆ []
```

```lean
sigaba problem BCFE128 : BoundedCollusionFE where
  Input := BitVec κ
  …
  Secure.Q := fun κ => κ ^ 2
  Secure.t := growth(2 ^ κ)
  …
  oracles := ? ⊆ [RandomOracle (fun κ => 2 * κ)]
```

### 8.2 Slots and holes

A problem names a primitive and assigns every slot either a value or a **hole**. Every slot must
be mentioned (a reviewer sees the whole problem in one place).

| Slot | Filled by the problem | Left as a hole |
| --- | --- | --- |
| type slot | `Attr := T` | `MPK := ?` (several at once: `MPK MSK := ?`) |
| function class | `Pred := BranchingPrograms S hS κ` | `Pred := ?` (rare: the submission would choose the class) |
| requirement argument | `Correct.t := growth(2 ^ κ)` | `Correct.t := ?` (the submission claims a value) |
| implementation | — | `implementation := ?` |
| cost of each algorithm | — | `cost Setup … := ?` |
| assumptions | — | `assumptions := ? ⊆ [list]` |
| oracles | — | `oracles := ? ⊆ [list]` |

Holes have kinds:

| Hole | Meaning |
| --- | --- |
| `?` | any value of the slot's type |
| `? ⊆ [list]` | a sublist of the given list (assumptions with their shapes may still be chosen, §9.3) |

There is no ranking hole: Lean only checks that a submission's claims are true, and a slower
implementation is a valid submission (§10.4).

### 8.3 What reviewers check

In a problem: which slots are fixed and to what, which are holes, and the allowed assumptions and
oracles. The primitive it names is reviewed once on its own.

## 9. Submissions

### 9.1 Example

```lean
sigaba submission ExpLUT : GrowingBranchingPE S hS where
  MPK := Bits; MSK := Bits; SK := Bits; CT := Bits
  implementation := ExpLUT.implementation S hS

  cost
    Setup  := growth(κ ^ 27)
    KeyGen := growth(κ ^ 27)
    Enc    := growth(κ ^ 27)
    Dec    := growth(κ ^ 27)

  oracles := []
  Correct assumes nothing
  Hiding  assumes CircularRingLWE.decision (shape := S) at size κ with growth(2 ^ (7 * κ))

theorem ExpLUT.spec : Spec (ExpLUT S hS) := …
```

(The growths are placeholders.)

### 9.2 Items

* **Holes.** Every hole of the problem is filled, and no fixed slot is touched; this is checked
  mechanically.
* **`implementation`**: a machine family for each algorithm, oracle machines if `oracles` is not
  empty.
* **`cost`**: one claimed growth per algorithm, or `bounded`. The cost of algorithm `a` at `κ` is
  its machine's `time + descLen + oracleCost` (§2.5), which is a worst case over all inputs of the
  sizes the problem fixed, since the clock is input-independent. The claim is **tight**, as
  today: `spec` proves an upper and a lower bound (the core's `TightCost`, or `CostRate.Matches`
  for `bounded`), so the claimed growth is the algorithm's actual growth and is unique.
* **`oracles`**: the oracles used, from the problem's list.
* **`R assumes …`**: for each requirement, the premises it relies on (§9.3), from the problem's
  list.
* **`spec`**: the proof, not reviewed.

### 9.3 Premises

`A (shape := θ) at size s with T` is the core's `Premise`: assumption `A` at shape `θ`, used at
size `s = α·κ^k·log^m κ` (a `Subst`), with required hardness `T`. A premise is valid when the
assumption's current strength covers `T` at that size (`Premise.Valid`, decidable). A submission
is eligible when all its premises are valid; when cryptanalysis lowers a strength, submissions
whose premises are no longer covered become ineligible.

### 9.4 The statement proved

`Spec u` for a submission `u` of problem `P`:

1. for every requirement `r` of `P`: if every premise of `r` holds, then for every implementation
   of every oracle in `u.oracles` satisfying its properties, the claim of `r` holds for
   `u.implementation`, with the slots and arguments of `P` and `u`;
2. for every algorithm `a`: the cost of `a` has exactly the claimed growth
   (`CostRate.Matches`: tight, §9.2).

### 9.5 What reviewers check

The filled slots except the proof: the costs claimed, the oracles used, and each requirement's
premises (which assumption, at which size, at which hardness).

### 9.6 Example with an oracle: Merkle's puzzle

```lean
/-- Two-message key agreement. -/
sigaba primitive KeyAgreement where
  types
    M₁ M₂ St Key
  given (unary κ)

  algorithms
    Alice₁ ()               → (m₁ : M₁, st : St)  randomized
    Bob    (m₁ : M₁)        → (m₂ : M₂, k : Key)  randomized
    Alice₂ (st : St, m₂ : M₂) → (k : Key)

  game KeyMismatch :=
    (m₁, st) ← Alice₁
    (m₂, k_B) ← Bob m₁
    k_A ← Alice₂ st m₂
    return k_A ≠ k_B

  game KeyRecovery :=
    (m₁, st) ← Alice₁
    (m₂, k) ← Bob m₁
    send (m₁, m₂)
    k' ← receive
    return k' = k

  requirement Correct (δ : ℝ) := Pr[KeyMismatch] ≤ δ
  requirement Secure (t : Growth) := SearchHard KeyRecovery at t

/-- Key agreement with a quadratic gap in the random-oracle model. -/
sigaba problem QuadraticKeyAgreement : KeyAgreement where
  M₁ M₂ St Key := ?
  implementation := ?
  Correct.δ := 1 / 2
  Secure.t  := growth(κ ^ 2)
  cost Alice₁ Bob Alice₂ := ?
  assumptions := ? ⊆ []
  oracles     := ? ⊆ [RandomOracle (fun κ => 4 * Nat.log2 (κ + 1) + 8)]

sigaba submission MerklePuzzle : QuadraticKeyAgreement where
  …
  oracles := [RandomOracle (fun κ => 4 * Nat.log2 (κ + 1) + 8)]
  Correct assumes nothing
  Secure  assumes nothing
```

* The algorithms call `Hash` (§7.3); the eavesdropper of `KeyRecovery` has the `Hash` channel and
  pays its cost.
* `Correct.δ` is a constant: the puzzle aborts with constant probability (no matching point,
  about `e^{-1}`), so a correctness bound of the form `1 / t` is out of reach.
* `Secure` follows from the public lazy-sampling law derived from the shared table,
  with no assumption.
* On an abort Alice outputs the empty key and Bob the encoding of his first point, which is never
  published: the abort is a `KeyMismatch`, and recovering Bob's key stays as hard as on a match.
  Since an abort has probability about `e^{-1}`, the protocol is trivial below `κ = 500`, where
  `Correct` would fail.

## 10. Assumptions

### 10.1 `sigaba assumption`

```lean
/-- Decision Module-LWE: tell `(A, A·s + e)` from a uniform pair `(A, u)`. -/
sigaba assumption Game (p : Params) (isReal : Bool) : decision :=
  s ← secretLaw p
  A ← $ Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q)
  e ← errorLaw p
  u ← $ (Fin p.m → Fin p.N → ZMod p.q)
  send (A, if isReal then sample A s e else u)

/-- Search Module-LWE. -/
sigaba assumption SearchGame (p : Params) : search :=
  s ← secretLaw p
  A ← $ Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q)
  e ← errorLaw p
  send (A, sample A s e)
  w ← receive
  return w = s
```

An assumption is a game at concrete parameters, without algorithms: a `decision` problem (a
distinguishing game, of type `Bool → game`; its claimed strength `t` means
`DecisionHard G at t`) or a `search` problem (an event game; `SearchHard G at t`). The core's `Problem` is non-interactive, so the script has no
game oracles, `require` or machine arguments; a decision game receives nothing, a search game
receives one answer after its last `send`.

### 10.2 Assumptions do not use oracles

An assumption is a claim about a concrete problem, so its game never calls an oracle. Where a
scheme uses an oracle, the dependency belongs to the **implementation**, and the security proof
reduces to oracle-free assumptions:

* A scheme that expands its public matrix `A` from a seed with `Hash` (as Kyber does) is a
  submission using `RandomOracle`. The proof uses uniform sampling on first access
  to `Hash seed` and reduces to plain Module-LWE (`ModuleLWE.Game`), which has a uniform `A`.
* Merkle's puzzle is a key-agreement submission using `RandomOracle`, proved from its shared
  table with no assumption (§9.6).

A reduction to an assumption is an adversary against an oracle-free game: it has no oracle
channels and simulates the oracle itself (for example by lazy sampling), paying for that
simulation in its own cost.

### 10.3 `sigaba register`

```lean
sigaba register ToyLWE.registered (θ : ℕ)
  strength growth(2 ^ (0.292 * κ))
  at size κ := ToyLWE (2 * κ) κ (κ ^ θ + 2)
```

### 10.4 Ranking

Lean checks that a submission's claims are true; it never compares submissions. The standings
(the board, the controller) order eligible submissions outside Lean, for example by the claimed
cost growths. Nothing prevents a slower submission from being valid.

## 11. What is not expressible

| Not expressible | Example | Instead |
| --- | --- | --- |
| Machines that depend on the adversary (`∀ A ∃ Sim`) or rewind it | non-black-box zero knowledge, rewinding extractors | `requirement N := <Lean Prop>` |
| Several adversaries that must not communicate | split-state leakage | `requirement N := <Lean Prop>` |
| Properties that are not about a game | size bounds | `requirement N := <Lean Prop>` |
| Targets relative to the honest cost | "`T^4` for the implementation's `T`" | not expressible, by design |
| Interactive assumptions | one-more DL | plain Lean |
| Claims uniform in a second size parameter | "for every `Q`, cost in `κ` and `Q`" | the problem fixes `Q` as a function of `κ`; two-variable growths would need a core change |
| Choosing an oracle implementation inside a primitive | — | the problem specifies allowed models (§7.3) |
| An assumption whose game calls an oracle | seeded Module-LWE | the implementation uses the oracle and the proof reduces to an oracle-free assumption (§10.2) |

Other idealized objects (ideal cipher, generic group) are new `sigaba oracle` declarations with
their properties; no language change.

## 12. Review aids

* `#sigaba_show X` prints the block that defined `X` (primitives, problems, submissions, oracles,
  assumptions).
* Every statement has one documented expansion; `Prog` and `Body` are plain inductives, so
  `#print` shows a script as constructors.
* Doc comments are copied onto the generated declarations.
* The macros never introduce `axiom`, `sorry`, `opaque`, `implemented_by` or `native_decide`.
* Reserved tokens: `sigaba`, `growth(`, `returns`, `#sigaba_show`. Every other keyword is
  non-reserved.

## 13. Trusted-core changes (implemented)

1. **Problems and submissions.** Replace `Submission P R` and `Spec P R` by a problem (a
   `Primitive` with its slots and arguments fixed, its registry of allowed assumptions and its
   list of allowed oracles) and a submission (implementation, oracles used, premises per
   requirement, cost per algorithm).
2. **Per-algorithm costs.** Remove `Primitive.cost`; a submission claims one tight growth per
   algorithm (`CostRate.Matches`, unchanged). `rankSubmissions` leaves the core (§10.4).
3. **Oracles.** An oracle registry beside the assumption registry: algorithms (public and
   private), cost functions, properties as definitions. `Impl` machines become oracle machines;
   requirements are quantified over oracle implementations satisfying the properties.
4. **Costs with oracles.** `Machine` cost includes the worst-case sum of oracle cost functions,
   for algorithms and for adversaries (`HardGame`'s `cost A`).
5. **Existential machines** in claims, with access to private oracle algorithms.
6. **Remove `ModelClaim`.** Assumptions stay oracle-free; random-oracle constructions become
   submissions (§9.6).

## 14. Decisions on the open questions

1. **Cost of existential machines.** `∃ Sim within s, claim` bounds the simulator's cost
   (`WithinCost`: for every `ε > 0`, eventually at most `2^{(s.c+ε)·…}`, its queries charged); `s` is
   a requirement argument fixed by the problem. Plain `∃ Sim, claim` stays available for notions
   where an unbounded machine is harmless.
2. **Abstract type slots.** A submission may fill a type slot with any type that has bits
   (`HasBits`).

## 15. Implementation

### 15.1 Files

| Part | Where |
| --- | --- |
| Core: oracles, oracle implementations, `Oracle.join` | `SigabaNeo/Trusted/Oracle.lean` |
| Core: `Machine.oracleCost`, `costWith` | `SigabaNeo/Trusted/Machine.lean` |
| Core: `Primitive` (no cost; `oracles`; requirements over an oracle and its implementations) | `SigabaNeo/Trusted/Primitive.lean` |
| Core: `Submission` (`uses`, `impl`, `deps`, `cost` per algorithm), `Spec` | `SigabaNeo/Trusted/Submission.lean` |
| Core: `HardGameWith` (adversary cost with queries charged) | `SigabaNeo/Trusted/Assumption.lean` |
| Standings by the largest claimed cost (outside the trusted core) | `SigabaNeo/Standings.lean` |
| `Bits`, `HasBits`, `Unary`, partial maps, `FunctionClass` | `SigabaNeoDSL/Vocab/Bits.lean` |
| Scripts, the run against an adversary, oracle channels (`Ext`) | `SigabaNeoDSL/Vocab/Script.lean` |
| Calls (`Call`: oracle-free or on the oracles' history) | `SigabaNeoDSL/Vocab/Call.lean` |
| Claims (`PrLe`, `PrLeInv`, `AdvLe`, `SearchHard`, `DecisionHard`, `WithinCost`, `PrLeAll`, `AdvLeAll`) | `SigabaNeoDSL/Vocab/Claim.lean` |
| Prover lemmas | `SigabaNeoDSL/Vocab/Lemmas.lean` |
| Direct oracle semantics and syntax | `SigabaNeoDSL/Vocab/StatefulOracle.lean`, `SigabaNeoDSL/Syntax/StatefulOracle.lean` |
| Commands | `SigabaNeoDSL/Syntax/Commands.lean`, `Script.lean`, `Growth.lean` |

### 15.2 Renames

| Before | Now |
| --- | --- |
| `Word`, `Encoding`, `encode`, `decode` | `Bits`, `HasBits`, `bits`, `fromBits` |
| index `n`, `at size n` | `κ`, `at size κ` |
| implicit `real` | a game of type `Bool → game`; `Adv` and `DecisionHard` supply the `Bool` |
| `requirement N : form := script` | `game N (args) := script` + `requirement N (args) := claim` |
| `simulator Sim …` statement | machine argument of a game + `∃ Sim` in the claim |
| `random × k`, primitive cost | `randomized`; per-algorithm cost claims in the submission |
| `wins if P`, `Prog.winsIf` | `return P`, `Prog.ret` |
| `PrWinsLe`, `IndistAt`, `winProb`, `Result.wins` | `PrLe`, `DecisionHard`, `eventProb`, `Result.event` |
| assumption kinds `wins`, `indistinguishable` | `search`, `decision` (the `Bool` is the last binder) |
| `sigaba model claim`, `random oracle H : D → C`, `ModelClaim`, `OracleModel` | `sigaba oracle` + a submission using it |
| hand-written `Submission`/`Spec P R` | `sigaba problem`, `sigaba submission`, `Spec u` |

### 15.3 Differences from the agreed design

* **Channel order** (§4.2): the oracles' algorithms come before the game oracles.
* **Oracle implementations** (§7.3) use history-based laws (`OracleImpl`) in the core.
  The DSL compiles direct state transitions into that interface.
* **Game oracle arguments** may be written `(x : T) (y : U)` or `(x : T, y : U)`.
* **`within`** is optional in `∃ M [within s], …` (§14.1).
* A problem also declares `X.premiseⱼ`, the premise on its `j`-th assumption with the shape type
  reduced, used by `sigaba submission`.

### 15.4 Migration

* `SigabaNeoStd`: the ciphers (`Cipher`, `OTP`), the UHF notions (`UHF`, `PolyUHF`) and the lattice
  assumptions are rewritten, with their proofs. `RandomOracle` and the `KeyAgreement` primitive
  with the `QuadraticKeyAgreement` problem are new. `MerklePuzzle` keeps its ideal analysis (an
  eavesdropper of cost `T` succeeds with probability at most `2 (T + 1) / (n² + 1)`), and the
  `MerklePuzzle` submission of §9.6 is proved (`SigabaNeoStd/Foundations/MerklePuzzle/Submission.lean`):
  oracle machines for the three algorithms (costs `κ³`, `κ⁴`, `κ³`), and the bridge from
  the public view of `RandomOracle` to a lazily sampled oracle. Bob's abort key is the encoding of his
  first point, and below `κ = 500` the protocol is trivial.
* `AdvancedEncryption`: `PredicateEncryption` is rewritten with four algorithms and no
  arguments of its own: the attributes and messages are type slots (`Attr`, `Msg`), the required
  predicates and the scheme's predicates are class slots (`Required ⊆ Attr → Bool`, fixed by the
  problem, and `Pred ⊆ Attr → Bool`, left to the submission), and the targets of `correctness`
  and `attributeHiding` are requirement arguments. The implementations keep their five machines
  (with `eval`), universes and parameters in the experiments (`PE.Experiment`); `PE.toImpl` and
  `PE.preds` turn them into submissions (the predicates are the words `eval` authorizes), and the
  bridges to the new requirements (`correctness_of_correct`, `expressiveness_of_expressive`,
  `Hiding.attributeHiding_of_indexed`) are proved. Each submission claims the cost of each
  algorithm, and all eight claims are proved (RingBTVW's KeyGen is `Θ(n^41)`). The two
  submissions fill `Pred` differently, so they are compared outside a common `Standings`.
* The `sigaba-problem-author` skill writes `sigaba primitive` and `sigaba problem`.
