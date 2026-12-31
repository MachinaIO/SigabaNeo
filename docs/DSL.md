# SigabaNeoDSL

A complete solution uses five declarations. The
[one-bit PKE walkthrough](../SigabaNeoStd/Lattices/PKE/README.md) shows the primitive and
problem declarations. The [DSL tests](../SigabaNeoDSL/Tests/)
also show named settings and several instances of the same game or oracle.

The [strong PRF](../SigabaNeoStd/Primitives/StrongPRF.lean),
[pseudorandom oracle](../SigabaNeoStd/Oracles/PseudorandomOracle.lean) and
[ideal obfuscation](../AdvancedCryptography/Obfuscation/IdealObfuscation.lean) definitions
illustrate independent input and output widths. The primitive and oracle blocks
declare the reusable interfaces. A concrete `sigaba problem` supplies its settings by
name as in the [standard library tests](../SigabaNeoStd/Tests/OracleModels/SizedPRF.lean).

Put each `sigaba primitive`, `assumption`, `oracle`, `problem` and `submission` in its own
top-level file. Lean checks the simple declaration name against the file name without
`.lean`, including case. Use a surrounding `namespace` for qualification. For example,
[`ExpLUT.lean`](../AdvancedCryptography/PE/ExpLUT.lean) declares `sigaba submission ExpLUT`
in `namespace AdvancedCryptography`. Supporting modules can live under `ExpLUT/`.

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
  some slots and leaves the rest as typed holes. A submission fills every hole and proves the result.
* **Proved versus defined.** A primitive's requirements are proved for each submission. An
  oracle's properties hold **by definition**. An assumption's hardness is **claimed** and may be
  attacked by cryptanalysis.

Ranking is separate from the trusted core (§10.4).

## 1. Kinds of declarations

All five declaration headers are parameterless. Reusable primitives, assumptions and
oracles declare named settings in a leading `slots` block. The problem fills these
settings by name. The submission closes every remaining hole and proves one closed
theorem. Use ordinary Lean definitions and lemmas for reusable calculations and proofs.

Algorithm inputs, game arguments, requirement fields and a decision game's world bit
are local to their respective blocks. They remain available in the DSL.

| Kind | Command | Contents | Status of its statements |
| --- | --- | --- | --- |
| Primitive | `sigaba primitive` | types, algorithms, games, requirements | proved per submission |
| Assumption | `sigaba assumption` | a parameterized game without algorithms or oracles | hardness is a hypothesis |
| Oracle | `sigaba oracle` | public and private algorithms, query prices, properties | properties specify the model |
| Problem | `sigaba problem` | fixed slots, holes, named assumptions with strengths, allowed oracles | reviewed by humans |
| Submission | `sigaba submission` | implementation circuit, oracle choice, dependencies and all proofs | checked by Lean |

A primitive never mentions oracles or assumptions. A problem lists which assumptions and oracles
submissions may use. A submission chooses among them. Only implementations depend on oracles:
assumptions never do (§10.2).

## 2. Basic vocabulary

### 2.1 Bits

Algorithms and adversaries are circuit programs (§2.5) that exchange words, so everything exchanged
is a bit string, of type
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

### 2.3 Resource bound literals

| Literal | Meaning |
| --- | --- |
| `growth(2 ^ κ)` | `2^κ` |
| `growth(2 ^ (c * κ))` | `2^{cκ}` |
| `growth(2 ^ (c * κ ^ d * log κ ^ e))` | `2^{c·κ^d·log^e κ}` |
| `growth(κ ^ a)` | `κ^a` |

Each literal elaborates to `SigabaNeo.Size .bound`. The coefficients are rational
literals such as `0.292` and `1/2`. Repeated powers of the same factor add their
exponents. The macro checks the base and proves the positivity requirements with
`norm_num`. Claims using these bounds (§5) hold for every coefficient slack
`ε > 0` on all sufficiently large `κ`. Ordinary `Size` expressions give exact
integer costs and dimensions. See [resource expressions](ASYMPTOTIC.md#one-resource-expression).

### 2.4 Size parameters

A size parameter other than `κ` (the collusion bound of bounded-collusion FE, a number of users,
…) is passed to algorithms as an argument of type `Unary`, whose bits are `1^q`, so that an
algorithm's input length, and so its cost, accounts for it. The same value is a game argument and
is fixed by the problem (§6, §9.3). Sizes built into types (`Fin κ → Byte`) are fixed by the
problem as types.

### 2.5 Programs and their cost

Submitted algorithms, adversaries, reductions and simulators are all circuit programs
([`Program`](../SigabaNeo/Trusted/Program.lean)): one algorithm of an implementation circuit
([CIRCUIT.md](CIRCUIT.md)) at one index `κ`. A family of programs, one per index, is non-uniform.
A program reads its input word from the input buffers of its algorithm and writes its output
word to the output buffers; an `oracle` node named `"i"` queries channel `i`. Component calls draw fair
coins; there is no other source of randomness.

The cost of a program at `κ` is exact:

```text
cost       = 1 + descLen circuit + exact work
costWith c = cost + query charges
```

* `descLen` is the description length of the circuit, including the bound `Impl.size` on the
  description length of the machine of every Component implementation it calls, so a hard-wired table
  is not free.
* The exact work is the exact number of steps of every Component call (`Impl.steps` at the sizes
  evaluated at `κ`) plus the glue of the circuit, with every loop at its full count.
* `costWith c` adds, for every oracle node executed, the largest charge `c` of a query of at most
  its number of bits (`Program.queryCost`, §7.2).

The reduction bounds use this program cost. Ranking compares the certified NAND
cost functions of the submitted circuits (§9.2, [CIRCUIT.md](CIRCUIT.md)).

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

  requirement Correct (t : Size .bound) := Pr[DecryptionError] ≤ 1 / t
  requirement Hiding  (t : Size .bound) := ∃ Sim, DecisionHard (AttributeHiding Sim) at t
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

  requirement Secure (Q : ℕ → ℕ) (t : Size .bound) :=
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
* Whether an input type has unbounded length is the problem author's responsibility: a program
  reads its input into buffers whose sizes are fixed at each `κ` (a longer word is cut), and the
  DSL does not check this.

### 3.4 `given`

`given t` is the tuple every algorithm receives first and the adversary receives as its input:
`encodeTuple [bits a, bits b, …]` for a tuple `(a, b, …)`, `bits t` otherwise. Usually
`given (unary κ)`.

### 3.5 `algorithms`

One row per algorithm: `Name (inputs) → (outputs) [randomized]`. Without `randomized` the
algorithm must be deterministic (when it queries oracles: deterministic given the oracle answers).
In scripts, `Name a b …` is a call whose output is read as the tuple of the declared output types.

There is **no cost line**: the costs of the algorithms are computed from the submission's
implementation circuit (§9.2).

`vocabulary n` (default `1`) declares the version of the circuit language in which submissions
write their implementations ([CIRCUIT.md](CIRCUIT.md)).

### 3.6 `def`

`def f (binders) := e` is a local definition, usable in games and requirements. `c returns v`
states that the deterministic call `c` returns `v`.

### 3.7 `game`

`game Name (arguments) := script` declares a game (§4). Arguments may be:

* values (`Q : ℕ → ℕ`, `δ : ℝ`, `b : Bool`), usable anywhere in the script;
* **programs**, written as a signature `(Sim : (mpk : MPK) → (ct : CT))`; `Sim a` is then a call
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
| `p ← e` | draw from a law `e : PMF β`, or run a call (algorithm, program argument, oracle algorithm) |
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

The adversary is one program. Its channels are, in order: `0` for messages, then one per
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
  part of the game's state, shared by all oracles; this is how several oracles share a table
  (§7.1). An assignment in an oracle body takes effect for every later query and statement.
* **Modifiers.**

  | Modifier | Meaning |
  | --- | --- |
  | `memo` | a repeated query gets the recorded answer, and the body is not run (lazy sampling); the record includes the challenger's queries |
  | `limit q` | the `(q+1)`-th query of the adversary fails a `require`: such adversaries are not admissible. `q` may mention `κ` and game arguments (`limit (Q κ)`) |
  | `once` | only the first query is answered; later ones get `[]` and are not recorded |
  | none | unlimited; the adversary's cost bounds the number of queries (each query adds at least one to its cost) |

  Without a modifier, an adversary of cost `c` may make up to `c` queries. Against a target
  `growth(2 ^ κ)` that is about `2^κ` queries, more than "polynomially many". A proof whose loss
  grows with the number of queries (a hybrid argument) may need a bound: the problem then fixes
  one with `limit (Q κ)`.
* **The challenger's queries** (`p ← O e`, `each`) run the same body, are read at the oracle's
  answer type, are not in the logs, do not count towards `limit`, and are answered after `close`.
* **Cost.** Game oracles are not charged to the adversary beyond the cost of the `oracle` node
  that makes the query.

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
| `Pr[G] ≤ 1 / t` | for every `ε > 0`, on all large `κ`: `Pr[G] ≤ 2^{-(c-ε)·κ^d·log^e κ}` (`t : Size .bound`) |
| `Adv[G'] ≤ ε` | at every `κ`, `Adv[G'] ≤ ε`; `Adv[G'] = 0` is perfect indistinguishability |
| `cost ≳ t · Pr[G]` | the adversary's cost is at least `t` times its success probability, asymptotically |
| `cost ≳ t · Adv[G']²` | the adversary's cost is at least `t` times its squared advantage, asymptotically |
| `∃ M, claim` | there is a family of programs `M` such that the claim holds (§5.2) |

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
* Statistical requirements quantify over programs of any cost. Statistical oracle properties
  quantify over all strategies (§7.2).
* `cost` includes the adversary's queries to the submission's oracles (§2.5). Probabilities
  include the oracles' randomness.
* `Pr[G] ≤ 1 / t` uses the same `Size .bound` and the same slack as the security targets, so
  `growth(2 ^ κ)` means "about `2^κ`" for both correctness and security. It is an asymptotic
  claim; an exact bound at every `κ` is written `Pr[G] ≤ ε`.

### 5.2 Existential programs

`∃ Sim, claim` means: there is a family `Sim : ℕ → Program ops`, chosen **before** `ε` and before
the adversary, such that the claim holds with `Sim κ` at index `κ`. The program's signature is the
one declared by the game argument it instantiates. Simulators, extractors and other existentially
quantified programs are therefore not a language concept: they are program arguments of games,
quantified in claims.

**Rule for oracles.** Existentially quantified programs may call the public and the **private**
algorithms of the submission's oracles (§7); universally quantified adversaries call only the
public ones. This is how a programmable random oracle is used by a simulator.

Open question (§14): a bound on the cost of existential programs.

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

The problem sets the following constraints so that a submission cannot weaken its task
by reducing the predicate class, setting `Q = 0` or lowering a security target.

* Supply every configuration field declared in `slots`. Examples include a cipher's
  parameter schedule, LWE parameters and the random oracle's output length.
* Fix the type slots that define the task, such as `Attr`, `Msg` and the function class `Pred`.
* Fix the relevant requirement arguments, including targets `t`, correctness bounds
  and size parameters such as `Q`.
* Choose the assumptions and oracles that a submission may use.

## 7. Oracles

### 7.1 A random oracle with one shared table

```lean
sigaba oracle RandomOracle where
  slots
    ℓ : ℕ → ℕ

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

A `slots` block names any settings, including widths and security targets.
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

Use a new line or a semicolon between statements. State fields cannot shadow settings or `κ`.
Arguments, patterns and locals cannot shadow state fields. Write an explicit result type to use the decoded value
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
sigaba oracle KeyedHash where
  slots
    t : Size .bound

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
  can call them. Existential programs can also call the private algorithms.
* A `cost` block gives one charge per algorithm. The length notation `|x|` measures
  the entire incoming word, including tuple framing. A direct declaration may omit
  the whole block for zero extra charge. The caller's own program cost still counts.
* A game may call its oracle's algorithms by name. The adversary in that game has
  only the message channel and the declared game oracles. Queries to game oracles
  have no extra charge (§4.3).
* Each `property` adds a condition to `Oracle.Holds`. Statistical properties quantify
  over all strategies. `DecisionHard G at t` and `cost ≳ t · Adv[G]²` quantify over
  adversary programs. Search forms and `Pr[G] ≤ 1 / t` remain primitive requirements.

#### A single hidden handle and online programming

[`PseudorandomOracle`](../SigabaNeoStd/Oracles/PseudorandomOracle.lean) draws one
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

[`IdealObfuscation`](../AdvancedCryptography/Obfuscation/IdealObfuscation.lean) is defined
independently of any specific oracle model (such as `RandomOracle` or
`PseudorandomOracle`). A problem supplies any mediated oracle (`advDirect := fun _ ↦ false`,
which preserves `isPublic` for honest algorithms and the real-world `Query` handler while
preventing direct adversary bypass). The game mediates all adversary queries through
`Query (op, q)`, so they cannot bypass the simulation.

| Stage in the ideal branch | Information and actions |
| --- | --- |
| Before submission | `S₁(st, op, q)` answers each oracle query directly and updates `st`. |
| Challenge | `S₂(st, size)` receives the description length and black-box access to the program on channel `0`. It returns the simulated obfuscation and next state. |
| After submission | `S₃(st, op, q)` answers each oracle query directly with the same black-box access and shared state `st`. |

`IdealSecure` requires one choice of simulator programs `(S₁, S₂, S₃)` before the
adversary and covers the entire interaction, matching Jain–Lin–Luo–Wichs Definitions 6–7.

### 7.3 Meaning of using an oracle

A direct declaration generates `O.model settings κ : StatefulOracle ops σ` with
`init : PMF σ` and `step : Fin ops → Bits → σ → PMF (Bits × σ)`. A stateless body
uses `Unit` as its state. The first condition of `O.Holds I` fixes the family
`I = fun κ ↦ (O.model settings κ).toImpl`. Extra properties are additional obligations
on this same family. An abstract declaration imposes only its properties.
A property can rule out all implementations, so check for an inhabitant before
relying on the universal quantifier in `Spec`.

The core's `OracleImpl` consumes a history of queries and replies. `toImpl` replays it
in order, conditioning the hidden state on each observed reply. On a zero-probability
reply the fallback uses the marginal next-state law. Such histories are unreachable in
a run of the model. `StatefulOracle.runWith_toImpl` proves that every adaptive oracle
program using the DSL interpreter with access to all channels has the same output law
as running the state transitions directly from a single initial draw.

When a submission uses an oracle `O`, the programs have one channel per algorithm.
Public callers receive the empty word on private channels. Each requirement holds
for every family satisfying `O.Holds`. The submission's algorithms, adversary and
existential programs share one history in a run. Game-oracle logs are separate.
A primitive can explicitly mediate specific channels via `Call` and `Ext` as in
`IdealObfuscation`. The primitive must specify the expected layout and the problem
must fix the allowed model.

## 8. Problems

### 8.1 A one-bit public-key encryption problem

[`BitPKE`](../SigabaNeoStd/Lattices/PKE/BitPKE.lean) fixes the message type, zero error
and the IND-CPA target. The implementation chooses representations of keys and
ciphertexts. Its allowed random oracle gives access to the matrix through a seed.

```lean
sigaba problem BitPKE : PublicKeyEncryption where
  Msg := Bool
  PK SK CT := ?
  implementation := ?
  Correct.δ := 0
  INDCPA.t := growth(2 ^ κ)
  assumptions
    Lattices.LWE
  oracles
    RO := RandomOracle
      ℓ := matrixBits
```

### 8.2 Slots and holes

Fill every setting declared in `slots` exactly once. In the problem body, primitive
settings go directly under the problem name and oracle or explicit assumption settings go
under the chosen local alias. Order does not matter. For example, `RO.ℓ` is an entire
length schedule; an unknown, repeated or missing setting is an error, and a setting cannot
be a hole. For a single-slot assumption whose parameter type implements `DSL.HasRegime`
(`LWE`, `RingLWE`, `ModuleLWE`, `CircularRingLWE`, and their search counterparts in
`SigabaNeoStd.Lattices.Regimes`), naming the assumption directly (e.g. `Lattices.LWE`)
allows any regime `r : LWERegime` (`p := r.params κ`) under local name `LWE`; writing
`RingLWE where (·.PolyModulus)` restricts allowed regimes by a predicate, and writing
`RingLWE (regime := r₀)` pins a single regime in the problem.

Other slots may be left to the submission. A submission fills each hole exactly
once and cannot change a fixed value.

| Slot | Fixed by the problem | Open for the submission |
| --- | --- | --- |
| Configuration | `p := fun κ ↦ params κ κ` | never |
| Type | `Msg := Bool` | `PK SK CT := ?` |
| Function class | `Pred := BranchingPrograms S hS κ` | `Pred := ?` |
| Requirement argument | `INDCPA.t := growth(2 ^ κ)` | `INDCPA.t := ?` |
| Implementation circuit | | `implementation := ?` (always) |

Every problem leaves `implementation := ?` to the submission. A problem has no cost holes: the
elaborator rejects `cost … := ?`, since costs are computed from the implementation circuit.

The `assumptions` and `oracles` blocks declare allowed choices. Omit a block
to allow none. Each name is local to the problem. Two rows can use the same game
or oracle with different parameters. Names must be distinct, even across blocks.
The oracle selection determines the order of the implementation's channels.

A primitive can route queries through its own game, as in `IdealObfuscation`.
Write `PrO := PseudorandomOracle (mediated := modelExists)` and then supply its
settings as usual. The term `modelExists` must prove `∃ I, O.Holds I` for that
configured instance `O`. This preserves its law and query charges and closes all
direct public channels. The primitive's game explicitly controls which operations
honest algorithms and simulators can use. A submission still selects `PrO` by name.

The problem generates `BitPKE.assumptions` and `BitPKE.registry`, plus
`BitPKE.premise.LWE` and `BitPKE.strength.LWE`. There is no separate
registration command. See §10.3 for shape parameters.

### 8.3 Review

Check the fixed slots and the scope given to the submission. In particular, check
the size schedule and initial strength of every allowed assumption, the parameters
and prices of every allowed oracle, and which correctness and security targets
are left open.

## 9. Submissions

### 9.1 A complete submission

The [Regev submission](../SigabaNeoStd/Lattices/PKE/Regev.lean) for `BitPKE`
uses the [`regev` circuit](../SigabaNeoStd/Lattices/PKE/Regev/Circuit.lean) and the proof
lemmas imported in `SigabaNeo.Lattices.PKE.Regev`.

```lean
sigaba submission Regev : BitPKE where
  PK SK CT := Bits
  implementation := regev
  circuits := SigabaNeo.Circuit.Direct.Compiler.standard
  costs
    let ℓ := Size.clog2 (κ + 2)
    let d := (κ + 1) ^ 3
    let w := 20 + 6 * ℓ
    let m := (d + 1) * w + κ + 8
    let add := 5 + (19 + 6 * ℓ) * 9
    let dot := d * (w * (w * 2 + add) + add)
    let bitDot := m * (w * 2 + add)
    KeyGen := m * ((κ + 1) * add + (κ + 1) * add + 10 * w) + m * (dot + add)
    Enc := d * bitDot + (bitDot + add)
    Dec := dot + 10 * w + add
  paper := Regev.Paper.book
  oracles := [RO]
  Correct assumes nothing
  INDCPA assumes LWE (regime := Regime.regime) with growth(2 ^ (32 * κ))
  proof
    costs
      KeyGen := by regev_cost keyGen_work
      Enc := by regev_cost enc_work
      Dec := by regev_cost dec_work
    realized := SigabaNeo.Circuit.Direct.Compiler.standard_correct regev Regev.supported Regev.wired
    Correct := correct _ rfl rfl
    INDCPA := fun h hd I hI => indcpa keyGenSpec encSpec efficient _ (fun _ _ => rfl) hd I hI
```

The smallest complete submissions are in the [DSL tests](../SigabaNeoDSL/Tests/)
and the [submission tests](../SigabaNeoStd/Tests/Submission/).

### 9.2 Items

* Fill the open slots and give `implementation := G`, one implementation circuit
  (`Circuit.Implementation`), usually written with the `circuit "title"` term
  ([CIRCUIT.md](CIRCUIT.md)). It has one algorithm named after each algorithm of the
  primitive; at index `κ`, algorithm `a` runs as the program `⟨G, a, κ⟩`
  (`Submission.program`). Its `oracle` node `"i"` queries algorithm `i` of the oracles used.
* Add `paper := B` to include a [mathematical construction](PAPER.md). The type of
  `B : SigabaNeo.Paper.Book G ops` uses this implementation and the actual number of
  joined oracle channels. A book of equations needs a parameter schedule and a page for
  every algorithm, in order, including auxiliary algorithms. Omitting the field selects
  `.trace` and yields a circuit trace with no mathematical presentation.
* Supply `circuits := f` and `realized := h` together. The first is a family of
  NAND networks, the second a proof that each network has exactly the source
  program's free interaction on every input. It covers every index, name,
  random draw and external reply, including auxiliary algorithms. See
  [the compiler theorem](../SigabaNeoStd/Circuit/Direct/Compiler/Program.lean)
  and [the wiring-only case](../tests/FirstBit.lean). Omitting both fields
  requires every expanded body to be an empty sequence.
* Choose oracle instances by their local names, as in `oracles := [RO]`.
  The default is the empty list. Unknown and repeated names are errors.
* Write a `costs` block with one `algorithm := expression` entry for every
  implementation algorithm, including helpers such as a simulator. Use `0`
  for pure wiring. Each expression has type `SigabaNeo.Size`. Inside this
  block, `κ` means `Size.kappa`, so `Echo := (κ + 1) * 32` states an exact
  formula. A name can also be a string literal, such as `"helper-1"`.
  Share subexpressions with `let name := expression` before the algorithm
  rows. Each binding has type `Size` and can use `κ` and earlier bindings.
  Bindings are local to this block and require no separate proofs. Only
  algorithm rows are scored. The Regev example uses `ℓ` for ⌈log₂(κ + 2)⌉,
  `d` for the dimension, `w` for the bit width and `m` for the row count.
  Use `nandParameters := params` for a shared, named environment of
  [rounded dimensions](CIRCUIT.md#rounded-public-dimensions). The default
  is `Circuit.NandParameters.empty`.
* Inside `proof`, add a second `costs` block with one `algorithm := proof`
  entry per formula. The DSL matches names regardless of order, checks that
  each occurs exactly once and generates `U.costs`. For a row `A := e` the
  proof must establish `∀ᶠ k in Filter.atTop, (U.data.network k "A").work =
  e.eval k (params.value k)`. When `work` proves this equality at every index,
  write `A := .of_forall work`. See the
  [single-algorithm example](../experiments/nanoclimb/EchoCopy.lean)
  and the [five-algorithm submission](../AdvancedCryptography/PE/ExpLUT.lean).
* List the premises of each requirement using `assumes` (§9.3).
* Alongside `costs`, supply one proof per requirement. Optional entries follow.
  `circuit :=` proves `G.Valid`, the generic rules of the circuit (default `by decide`);
  `deterministic :=` proves `U.data.Deterministic`, that the algorithms without
  `randomized` call no randomized Component (default `by decide`); `valid :=` proves premise
  validity (§9.3). The order of proof entries is immaterial. Missing,
  duplicate and unknown entries are errors. A proof may call previously established
  Lean lemmas or use an inline `by` block. A submission depending on `sorry` or
  on any axiom outside the verifier's allowlist (`propext`, `Classical.choice`,
  `Quot.sound`) is an error, including through earlier lemmas.

### 9.3 Premises

`Correct assumes nothing` makes correctness independent of every hardness premise.
For ledger-managed regime families (`LWERegime`, `RingLWERegime`,
`ModuleLWERegime`, `CircularRingLWERegime`), the problem omits an inline
`strength` clause, and the submission specifies the regime and premise rate needed
by its security reduction (`at size κ` is the default when omitted), as in
`INDCPA assumes LWE (regime := Regime.regime) with growth(2 ^ (32 * κ))` (or
`assumes RingLWE with growth(...)` when the problem already fixed `(regime := r₀)`).
Eligibility against the attack-derived `effectiveStrength` is checked by
`sigaba verify --ledger` ([ASSUMPTIONS.md](ASSUMPTIONS.md)).

For self-contained toy problems that fix an explicit initial strength on an assumption,
`assumes A` requests that initial strength at the identity size, or
`assumes A at size s with T` requests a particular size and rate covered by
`Size.covers`. Separate several premises with commas. For a symbolic
comparison that needs reasoning, add `valid := by …` to the proof block.
Its goal is validity of all dependencies at the problem's initial registry.

[ExpLUT](../AdvancedCryptography/PE/ExpLUT.lean) uses a regime-indexed premise for
weak attribute hiding. The [problem](../AdvancedCryptography/PE/GrowingBranchingPE.lean)
allows both `CircularRingLWE` and `RingLWE`. The submission selects only the circular
assumption, with the regime determined by the width `Sw`.

```lean
  correctness assumes nothing
  attributeHiding assumes CircularRingLWE (regime := Regime.regime Sw)
    with growth(2 ^ (32 * κ))
```

The problem omits a local strength for these families. Eligibility under the
[assumption ledger](ASSUMPTIONS.md) requires a separate check.

### 9.4 The statement proved

For `sigaba submission U : X where …`, let `P` denote `X` with its remaining
holes filled. The elaborator produces the following declarations.

| Name | Meaning |
| --- | --- |
| `U.data` | the `Submission P X.registry` with the circuit, the selected oracles and the dependencies |
| `U.target` | `Submission.Goal P X.assumptions U.data` |
| `U.costs` | the theorem [`U.data.HasNandCosts rows params`](../SigabaNeoDSL/Vocab/NandCosts.lean) |
| `U` | the theorem with type `U.target` |
| `U.1` | the full `Spec P X.registry U.data` |
| `U.2` | `U.data.Valid (Registry.initial X.assumptions)` |

Each requirement proof receives a proof of `U.data.Deterministic`, a function giving
`d.Holds` for each of its own premises, an oracle implementation family and a proof of
its properties. Its goal is the requirement on that implementation. `Spec` also contains
`U.data.circuit.Valid`, `U.data.Matches` and `U.data.Deterministic`. The DSL checks that the
circuit has the problem's vocabulary version and every required algorithm. The theorem includes every
one of these obligations. No separately written goal, validity or solution declaration
is needed. All four generated declarations are closed.

### 9.5 Verification

Inspect the complete block with `#sigaba_show U`. The CLI reconstructs the trusted
target from the submission data. For Regev, run this from a built Core checkout.

```sh
./bin/sigaba verify --module SigabaNeoStd.Lattices.PKE.Regev --theorem SigabaNeo.Lattices.PKE.Regev --json
```

The checker requires the actual declaring module of `U`, `U.data` and `U.target`.
It checks the closed type and the application of `Submission.Goal` to those data.
The kernel replays the submission, local imports and any imported Std, DSL and
SigabaNeoLatex modules. Use `sigaba statement submission --import M --theorem U` to
print source for a type check.

For an external package, use `sigaba verify --project DIR --module M --theorem U --json`.
By default this checks the submission for its own declared problem. Supply
`--against FILE` to require an independently reviewed problem. Review the instance
choices, premise sizes and rates, and query prices alongside the proof. See
[independent verification](VERIFICATION.md) for both workflows.

### 9.6 Key agreement with no hardness assumptions

The [key agreement problem](../SigabaNeoStd/Crypto/QuadraticKeyAgreement.lean) allows a
single named random oracle.

```lean
sigaba problem QuadraticKeyAgreement : KeyAgreement where
  M₁ M₂ St Key := ?
  implementation := ?
  Correct.δ := 1 / 2
  Secure.t  := growth(κ ^ 2)
  oracles
    RO := RandomOracle
      ℓ := quadraticTagLen
```

A submission (for example Merkle's puzzles) writes `Correct assumes nothing` and
`Secure assumes nothing`. Each requirement must then hold for every oracle implementation
satisfying the properties. The eavesdropper can query the public hash operation and pays
its declared price. The library currently has no submission for this problem.

## 10. Assumptions

### 10.1 `sigaba assumption`

[`ModuleLWE.lean`](../SigabaNeoStd/Lattices/ModuleLWE.lean) defines the decision game.

```lean
sigaba assumption ModuleLWE where
  slots
    p : Params
  decision (real : Bool) :=
    s ← secretLaw p
    A ← $ Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q)
    e ← errorLaw p
    u ← $ (Fin p.m → Fin p.N → ZMod p.q)
    send (Cslib.Crypto.ModuleLWE.encodeSample
      (A, if real then Cslib.Crypto.ModuleLWE.sample A s e else u))

```

[`SearchModuleLWE.lean`](../SigabaNeoStd/Lattices/SearchModuleLWE.lean) defines the search game.

```lean
/-- **Search Module-LWE**: recover the secret `s` (as `encodeSecret s`) from `(A, A·s + e)`. -/
sigaba assumption SearchModuleLWE where
  slots
    p : Params
  search :=
    s ← secretLaw p
    A ← $ Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q)
    e ← errorLaw p
    send (Cslib.Crypto.ModuleLWE.encodeSample (A, Cslib.Crypto.ModuleLWE.sample A s e))
    w ← receive
    return w = encodeSecret s
```

An assumption is a game at concrete parameters, without algorithms: a `decision` problem (a
distinguishing game, of type `Bool → game`; its claimed strength `t` means
`DecisionHard G at t`) or a `search` problem (an event game; `SearchHard G at t`). The core's `Problem` is non-interactive, so the script has no
game oracles, `require` or program arguments; a decision game receives nothing, a search game
receives one answer after its last `send`.

An `alias` specializes all slots of another game by name. For example,
[ordinary LWE](../SigabaNeoStd/Lattices/LWE.lean) defines its decision game in
terms of Module-LWE. Its own `p` is supplied by the problem.

```lean
sigaba assumption LWE where
  slots
    p : Params
  alias ModuleLWE
    p := p.toModule
```

### 10.2 Assumptions do not use oracles

An assumption is a claim about a concrete problem, so its game never calls an oracle. Where a
scheme uses an oracle, the dependency belongs to the **implementation**, and the security proof
reduces to oracle-free assumptions:

* A scheme that expands its public matrix `A` from a seed with `Hash` (as Kyber does) is a
  submission using `RandomOracle`. The proof uses uniform sampling on first access
  to `Hash seed` and reduces to plain Module-LWE (`ModuleLWE`), which has a uniform `A`.
* Merkle's puzzles are a key-agreement submission using `RandomOracle`, proved from its shared
  table with no assumption (§9.6).

A reduction to an assumption is an adversary (a circuit program) against an oracle-free game: it has no oracle
channels and simulates the oracle itself (for example by lazy sampling), paying for that
simulation in its own cost.

### 10.3 Families and shapes

A game describes a single parameter choice. The problem turns it into a family
by giving a schedule in `κ` and an initial strength. A shape binder lets one
row describe several schedules. For example, this row from
[`ToyPE`](../SigabaNeoDSL/Tests/ToyPE.lean) uses a natural-number shape.

```lean
  assumptions
    Square (θ : ℕ) := SquareToyLWE
      k := κ
      q := κ ^ θ
      strength growth(2 ^ (0.292 * κ))
```

A submission chooses a particular shape with `Square (shape := 3)`.
Without a binder, the row uses the unique shape `()`.

### 10.4 Ranking

[Standings](../SigabaNeo/Standings.lean) operates outside the trusted core.
Import `SigabaNeoStd.Circuit.Asymptotic` for `Submission.score` and
`Standings.ranked`. Pass `⟨_, U.costs⟩` as the entry's evidence. The
objective selects a nonempty list of algorithms in priority order from the full
table. The DSL requires the theorem even when a formula falls outside the
comparison language. A selected formula that cannot be normalized gives no rank.
The [comparison rules](CIRCUIT.md#certified-comparison-of-cost-functions)
retain constants and lower terms and ignore finite special cases.
An empty order, duplicate names or missing requested algorithms give no score.
Ties preserve submission order. When a circuit has [rounded public dimensions](CIRCUIT.md#rounded-public-dimensions),
use `U.data.HasNandCosts rows params` with the same `params` for all entries.
An inconclusive comparison returns `none`. A slower submission can still be a correct proof.

## 11. What is not expressible

| Not expressible | Example | Instead |
| --- | --- | --- |
| Simulators that depend on the adversary (`∀ A ∃ Sim`) or rewind it | non-black-box zero knowledge, rewinding extractors | `requirement N := <Lean Prop>` |
| Several adversaries that must not communicate | split-state leakage | `requirement N := <Lean Prop>` |
| Properties that are not about a game | size bounds | `requirement N := <Lean Prop>` |
| Targets relative to the honest cost | "`T^4` for the implementation's `T`" | not expressible, by design |
| Interactive assumptions | one-more DL | plain Lean |
| Claims uniform in a second size parameter | "for every `Q`, cost in `κ` and `Q`" | the problem fixes `Q` as a function of `κ`; two-variable growths would need a core change |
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

## 13. Trusted definitions

The DSL expands to `Primitive`, `Assumption`, `Oracle` and `Submission` values
and a theorem of `Submission.Goal`. It also emits `U.costs` for rankings.
The target pairs `Spec` with initial validity
over the same family of assumptions. The kernel checks both components. Eligibility
under a revised strength schedule is a separate `Submission.Valid` check.

## 14. Decisions on the open questions

1. **Cost of existential programs.** `∃ Sim within s, claim` bounds the simulator's cost
   (`WithinCost`: for every `ε > 0`, eventually at most `2^{(s.c+ε)·…}`, its queries charged); `s` is
   a requirement argument fixed by the problem. Plain `∃ Sim, claim` stays available for notions
   where an unbounded program is harmless.
2. **Abstract type slots.** A submission may fill a type slot with any type that has bits
   (`HasBits`).

## 15. Implementation

### 15.1 Files

| Part | Where |
| --- | --- |
| Core: oracles, oracle implementations, `Oracle.join` | `SigabaNeo/Trusted/Oracle.lean` |
| Circuit programs: runs, exact cost `cost` and `costWith`, `Deterministic` | `SigabaNeo/Trusted/Program.lean` |
| Implementation circuits, Components and implementations, metrics, checks, printed forms | `SigabaNeo/Trusted/Circuit/` |
| The `circuit "title"` term | `SigabaNeoDSL/Syntax/Circuit.lean` |
| Core: `Primitive` (no cost; `oracles`; requirements over an oracle and its implementations) | `SigabaNeo/Trusted/Primitive.lean` |
| `Submission`, `Spec`, `Submission.Valid` and the joint target `Submission.Goal` | `SigabaNeo/Trusted/Submission.lean` |
| NAND cost table, coverage and physical count equality | `SigabaNeoDSL/Vocab/NandCosts.lean` |
| Core: `HardGameWith` (adversary cost with queries charged) | `SigabaNeo/Trusted/Assumption.lean` |
| Closed submission checks and library replay | `SigabaNeo/Trusted/Check.lean`, `python/sigaba_verify.py` |
| Standings by packed circuit metrics (outside the trusted core) | `SigabaNeo/Standings.lean` |
| `Bits`, `HasBits`, `Unary`, partial maps, `FunctionClass` | `SigabaNeoDSL/Vocab/Bits.lean` |
| Scripts, the run against an adversary, oracle channels (`Ext`) | `SigabaNeoDSL/Vocab/Script.lean` |
| Calls (`Call`) | `SigabaNeoDSL/Vocab/Call.lean` |
| Stateful oracle declarations | `SigabaNeoDSL/Syntax/StatefulOracle.lean`, `SigabaNeoDSL/Vocab/StatefulOracle.lean` |
| Claims (`PrLe`, `PrLeInv`, `AdvLe`, `SearchHard`, `DecisionHard`, `WithinCost`, `PrLeAll`, `AdvLeAll`) | `SigabaNeoDSL/Vocab/Claim.lean` |
| Prover lemmas | `SigabaNeoDSL/Vocab/Lemmas.lean` |
| Commands | `SigabaNeoDSL/Syntax/Commands.lean`, `Script.lean`, `Size.lean` |

### 15.2 Renames

| Before | Now |
| --- | --- |
| `Word`, `Encoding`, `encode`, `decode` | `Bits`, `HasBits`, `bits`, `fromBits` |
| index `n`, `at size n` | `κ`, `at size κ` |
| implicit `real` | a game of type `Bool → game`; `Adv` and `DecisionHard` supply the `Bool` |
| `requirement N : form := script` | `game N (args) := script` + `requirement N (args) := claim` |
| `simulator Sim …` statement | program argument of a game + `∃ Sim` in the claim |
| `random × k`, primitive cost | `randomized`; costs computed from the submission's circuit |
| `wins if P`, `Prog.winsIf` | `return P`, `Prog.ret` |
| `PrWinsLe`, `IndistAt`, `winProb`, `Result.wins` | `PrLe`, `DecisionHard`, `eventProb`, `Result.event` |
| assumption kinds `wins`, `indistinguishable` | `search`, `decision` (the `Bool` is the last binder) |
| `sigaba model claim`, `random oracle H : D → C`, `ModelClaim`, `OracleModel` | `sigaba oracle` + a submission using it |
| hand-written `Submission`/`Spec P R` | `sigaba problem` and a `sigaba submission` theorem |

### 15.3 Differences from the agreed design

* **Channel order** (§4.2): the oracles' algorithms come before the game oracles.
* **Oracle implementations** (§7.3) use history-based laws (`OracleImpl`) in the core.
  Direct declarations compile initial distributions and transitions to that interface.
* **Game oracle arguments** may be written `(x : T) (y : U)` or `(x : T, y : U)`.
* **`within`** is optional in `∃ M [within s], …` (§14.1).
* A problem declares `X.premise.A` and `X.strength.A` for each named assumption `A`.

### 15.4 Migration

1. Remove declaration parameters. Move reusable settings to a leading `slots`
   block and supply their values in the problem. Specialize generic proofs
   in the submission's proof fields.
2. Move each standalone registration's game, optional shape binder and initial
   strength into the problem's `assumptions` block. Place allowed oracle
   instances under `oracles`. Use the local names in the submission.
3. Replace positional helpers such as `X.premise0` with `X.premise.A`. The
   short form `assumes A` records the full initial strength at the identity size.
4. Move the proofs into the submission's `proof` block. Use `U.data` wherever
   the implementation was needed, `U.1` for its specification and `U.2` for
   initial validity. Remove the separate goal and solution declarations.
5. Give the implementation as one circuit (`implementation := G`, [CIRCUIT.md](CIRCUIT.md)).

#### Library examples

* `SigabaNeoStd`: the cipher notions (`Cipher`), the UHF notions (`UHF`) and the lattice
  assumptions, with their proofs. `RandomOracle` and the `KeyAgreement` primitive
  with the `QuadraticKeyAgreement` problem.
* [AdvancedCryptography](../AdvancedCryptography/README.md) specializes `PredicateEncryption`
  in [GrowingBranchingPE](../AdvancedCryptography/PE/GrowingBranchingPE.lean).
  The primitive takes a predicate class `Pred`. The problem fixes it with
  `Pred := BranchingPrograms width width_pos κ`. The [ExpLUT circuit](../AdvancedCryptography/PE/ExpLUT/Circuit.lean)
  supplies `setup`, `enc`, `keyGen`, `dec` and the simulator `Sim`.

* The optional [problem-authoring reference](../plugin/skills/sigaba/references/problem-authoring.md)
  covers `sigaba primitive`, `sigaba problem` and human review.
