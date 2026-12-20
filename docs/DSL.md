# SigabaNeoDSL: game-based definitions of primitives and assumptions

Status: **implemented** (`SigabaNeoDSL/`), with examples in `SigabaNeoDSL/Tests/Examples.lean`.
In `SigabaNeoStd`, the ciphers (`Foundations/Cipher.lean`), the hash notions
(`Foundations/UHF.lean`) and the lattice assumptions (`Lattices/ModuleLWE.lean`, `RingLWE.lean`,
`LWE.lean`, `CircularRingLWE.lean`) and Merkle's puzzle (`Foundations/MerklePuzzle.lean`, a
model claim, §6.3) are written in the DSL, and their proofs (`OTP`, `PolyUHF`, the lattice
instantiations, the puzzle's random-oracle bound) are ported. Predicate encryption
(`AdvancedEncryption/PE.lean`) is written in it too, and its submissions are proved through
agreement theorems (§9). Backward compatibility with the earlier hand-written
definitions is **not** a goal: their statements (and semantic IDs) changed (§9).

## 0. Goal

Humans must review the meaning of every primitive and assumption: the kernel checks that proofs
match statements, not that statements say what was intended. Without the DSL a reviewer
reconstructs the paper-level definition from plumbing (positional decoding, `StateT` oracle
handlers, oracle channel numbers, ε/filter quantifiers, admissibility flags).

The DSL has **one central concept, the game**: a challenger written as a straight-line script that
talks to one adversary. Every security property, every correctness property and every hardness
assumption is a game plus one of four requirement forms. Everything else (channels, oracle state,
ε, filters, quantifier order, decoding, cost bookkeeping) is fixed once by the DSL's semantics and
never written in a definition.

Non-goals: no change to the meaning of `SigabaNeo/Trusted`; no external code generator.

## 1. Concepts

| Concept | What the author writes |
| --- | --- |
| Parameters | the primitive's arguments: schedules in the security index `n`, universes, the target growth |
| Algorithms | one table row per algorithm: inputs, outputs, randomized or not, runs counted in the cost |
| Game | a script: sampling, algorithm calls, `send`/`receive` exchanges with the adversary, oracles, `require`, `wins if` |
| Requirement | one of four forms applied to a game (§4), or a plain proposition |

A **primitive** is parameters, algorithms and requirements. An **assumption** is a game with no
algorithms; its strength is given when it is registered.

## 2. Architecture

### 2.1 The library

```toml
[[lean_lib]]
name = "SigabaNeoDSL"
roots = ["SigabaNeoDSL"]
globs = ["SigabaNeoDSL", "SigabaNeoDSL.+"]
```

Dependency order: `SigabaNeo` (core) ← `SigabaNeoDSL` ← `SigabaNeoStd` ← DAG definitions and other
projects. `SigabaNeoDSL` imports only the core, Mathlib, cslib and cslib-frontier.

| Module | Contents |
| --- | --- |
| `Vocab/Encoding` | `Word`, the class `Encoding` (injective `α ↪ Word`), `encode`, `decode`, instances |
| `Vocab/Script` | The **deep embedding**: `Prog` (scripts), `Body` (oracle bodies), the interpreter (`Prog.advance`, `Prog.drain`, `handler`, `Prog.run`), `Result.wins`/`guess`, `Prog.Admissible`, `winProb`, `guessProb`, `OracleLog` |
| `Vocab/Call` | `Outs` (typed output tuples), `AlgCall` (algorithm and simulator calls), `uniform`, `iid`, `Drawable`, `Answerable` |
| `Vocab/Requirement` | The four requirement forms `PrWinsLe`, `PrGuessLe`, `WinsAt`, `IndistAt` |
| `Vocab/Spec` | `PrimitiveSpec.toPrimitive` (with the cost fixed by the table), `AssumptionGame.problem`, `register` |
| `Vocab/Model` | `randomOracle`, the oracle model of `sigaba model claim` |
| `Vocab/Lemmas` | Lemmas for provers: `PrWinsLe.of_forall_inputs` (§4.4) |
| `Syntax/Growth` | `growth(…)` literals |
| `Syntax/Script` | Script statements and their translation to `Prog`/`Body` |
| `Syntax/Commands` | `sigaba primitive`, `sigaba assumption`, `sigaba register`, `sigaba model claim`, `returns`, `#sigaba_show` |
| `Tests/` | Examples (PE, EUF-CMA, a random-oracle game, LWE-style assumptions) and semantic checks |

### 2.2 Why a deep embedding

A definition written in the DSL elaborates to a **value** of a datatype (`Prog`, `PrimitiveSpec`,
`AssumptionGame`), one constructor or typed helper per statement, and the meaning comes from a few
generic functions defined once in `Vocab` (`Prog.run`, the requirement forms, `toPrimitive`,
`AssumptionGame.problem`, `register`). Reviewers therefore trust:

* the generic `Vocab` definitions, reviewed once by maintainers, like the core;
* the notation, a near-literal transcription of constructors (no per-definition generated
  interpreter code to inspect).

The syntax layer is macros plus one `elab` (`sigaba primitive`, which records the block's source
for `#sigaba_show` and elaborates the macro expansion). It never introduces `axiom`, `sorry`,
`opaque`, `implemented_by` or `native_decide`, and copies doc comments onto the generated
declarations.

### 2.3 Platform changes

| Place | Change |
| --- | --- |
| `lakefile.toml` | the lib; added to `defaultTargets` |
| `python/dag.py` | `"SigabaNeoDSL"` in `IMPORT_ROOTS`; the DSL sources are part of the text fingerprint |
| `SigabaNeo/Trusted/Check.lean` step 5 (**trusted**) | root `SigabaNeoDSL` is treated like `SigabaNeoStd`: modules in the definitions' import closure are part of the meaning, the others are replayed in the kernel |
| `docker/Dockerfile` | builds and ships the lib |
| `SigabaNeo/Platform/Lint.lean` | none: DAG files may use imported syntax, not declare it; the DSL's keywords are none of the lint's forbidden atoms |

### 2.4 Reserved words

`SigabaNeoStd` imports the DSL, so its tokens are reserved in every workspace. The new reserved
tokens are **`sigaba`** (every command starts with it), `growth(`, `returns` and
`#sigaba_show`. Every other keyword is non-reserved (the syntax categories use
`behavior := both`), so `send`, `oracle`, `real`, `wins`, `given`, … remain usable as identifiers
elsewhere.

## 3. Games

### 3.1 Encodings

Every value exchanged with the adversary or an algorithm is a bit string. Types carry their
encoding through `Encoding α` (an embedding `α ↪ Word`; `decode` is its partial inverse).
Instances: `Word` (itself), `Unit`, `Bool`, `ℕ` (binary), `Fin k`, `ZMod q` (`[NeZero q]`),
products, `List`, `Option`, `Fin k → α`, `Matrix (Fin m) (Fin k) α`; products, lists and functions
use the core's `encodeTuple`. A universe structure exposes encodings of its types as instance
fields (`[encAttr : Encoding Attr]` with `attribute [instance]`).

### 3.2 Statements

A script is a sequence of statements, one per line (or separated by `;`). In a primitive's
scripts the parameters, the algorithms and the block's `def`s are in scope, and `n` is the index.

| Statement | Meaning | Expansion |
| --- | --- | --- |
| `p ← $ T` | uniform over the finite type `T` | `Drawable.prog (uniform T) fun p => …` |
| `p ← receive` | the adversary's next message, decoded at the type of `p` | `Prog.recv fun p => …` |
| `p ← e` | draw from a law `e : PMF β`, or run a call `e : AlgCall β`; `p` has type `β` | `Drawable.prog e fun p => …` |
| `let x := e` | local definition | `let x := e; …` |
| `send e` | give `e` to the adversary | `Prog.give e …` |
| `require P` | admissibility condition (§3.5) | `Prog.require P …` |
| `wins if P` | ends a winning game | `Prog.winsIf P` |
| `oracle O (x : T) … [memo] [limit q] [once] := body` | from here on the adversary may query `O` (§3.4) | `Prog.oracle memo (Body.args fun x => …) …` |
| `close O` | `O` stops answering | `Prog.close i …` |
| `simulator Sim (x : T, …) → (y : U, …)` | first statement only: an existential simulator (§4.2) | |

`p` is a name, a typed name `(x : T)` or a tuple pattern `(a, b, c)`. `x ← iid D k` draws `k`
independent values. No loops.

### 3.3 Interaction semantics

The adversary is one machine `A : Machine (1 + #oracles)`.

* **Input.** `A` starts on the encoding of the primitive's `given` tuple (§5.1) if the script
  sends nothing before its first `receive`, and otherwise on `encodeTuple (given :: sends)`, with
  every word sent before the first `receive`.
* **Channel 0 (messages).** When `A` writes `w` on channel 0, `w` becomes the value of the pending
  `receive`; the script runs to its next `receive` (or its end), and the reply is the word sent in
  between if there is exactly one, otherwise their tuple. After the end, channel 0 answers `[]`.
* **Final output.** If `A` halts while the script waits at a `receive`, its output word is that
  `receive`'s value, and any later `receive` gets the empty word. So a search game is
  "`ans ← receive`; `wins if …`" and the adversary simply outputs its answer. In a guessing game,
  `A`'s final output `[true]` means "real".
* **The adversary's decoding failures.** A message that does not decode at the expected type is
  ignored: it is answered with the empty word and the `receive` keeps waiting. If the adversary
  halts with an output that does not decode as the pending `receive`'s value, the game is lost
  (no win; in a guessing game, the guess "ideal").
* **Honest decoding failures (faults).** An algorithm output that does not decode at its declared
  type is a fault, and counts in the adversary's favour: a win in a winning game, and the correct
  guess (the world itself) in a guessing game.

### 3.4 Oracles and their logs

```lean
oracle Sign (m : Word) := Sign sk m
oracle KeyGen (C : Word) := require ¬ Authorized C x; KeyGen msk C
oracle H (s : Word) memo limit (2 ^ n) := h ← $ Fin (2 ^ ℓ); h
```

* Oracles get channels `1, 2, …` in declaration order. A query decodes its arguments (several
  arguments are one tuple; failure: answer `[]`, nothing recorded), runs the body (statements
  separated by `;`, ending with the answer: a value, a law or a call), records the query and its
  answer, and answers.
* **Logs.** In every statement after the declaration (and in the oracle's own body and in later
  oracles' bodies), `O.queries : List Args`, `O.log : List (Args × Word)` (with the answers) and
  `O.count : ℕ` read the log at that point.
* **`memo`**: a repeated query gets the recorded answer and the body is not run (lazy sampling).
* **`limit q`**: the `(q+1)`-th query fails a `require` (§3.5): adversaries making more than `q`
  queries are not admissible.
* **`once`**: only the first query is answered; every later one is answered `[]` and not recorded
  (as a query that does not decode). Unlike `limit 1`, asking again is allowed and useless.
* `close O` ends the oracle's availability.

### 3.5 Admissibility

`require P` (in the script or an oracle body) restricts the adversaries a requirement speaks about:
an adversary is **admissible** if, with probability `1` (and in both worlds of a guessing game), no
`require` it reaches fails. Requirements quantify over admissible adversaries only; in the
asymptotic forms an inadmissible adversary has gain `0`. A failing `require` in the script also
ends the game (no win; in a guessing game, the guess "ideal"), so the algorithms after it never
run on inputs it excludes; a `require` in an oracle body only records the failure, and the body
runs on (the answers an inadmissible adversary gets do not matter).

## 4. Requirements

### 4.1 The four forms

| Form | Statement, for every admissible adversary `A` | Over the family | Vocab |
| --- | --- | --- | --- |
| `Pr[wins] ≤ ε` | `Pr[A wins] ≤ ε` | at every `n` (statistical, any cost) | `PrWinsLe` |
| `Pr[guess] ≤ ε` | `|Pr[A says real ∣ real] − Pr[A says real ∣ ideal]| ≤ ε` | at every `n` | `PrGuessLe` |
| `wins at t` | `cost A ≳ t(n) · Pr[A wins]` | asymptotically | `WinsAt` |
| `indistinguishable at t` | `cost A ≳ t(n) · (Pr[real ∣ real] − Pr[real ∣ ideal])²` | asymptotically | `IndistAt` |

`cost A ≳ t(n) · g` is the core's `HardGame`: for every `ε > 0`, for all large `n`, every
admissible `A` has `2^{(c − ε)·n^d·log₂^e n} · g ≤ cost A`, where `t = ⟨c, d, e⟩` and
`cost = time + descLen`. The ε/filter structure exists only there.

### 4.2 Simulators

`simulator Sim (mpk : Word) → (ct : Word)` as the first statement means: there exists a
**family** `Sim : ℕ → Machine`, chosen before `ε` and before the adversary, such that the
requirement holds with `Sim n` at index `n`. `Sim a …` is a call (run on the given tuple and the
encoded arguments; its output word is read as the tuple of its outputs).

### 4.3 Growth literals

`growth(2 ^ n)`, `growth(2 ^ (c * n))`, `growth(2 ^ (c * n ^ d * log n ^ e))`, `growth(n ^ a)`,
with rational literals (`0.292`, `1/2`); side conditions by `norm_num`.

### 4.4 Correctness as a game

Correctness is a `Pr[wins] ≤ ε` requirement in which the adversary chooses the inputs:

```lean
requirement Correct : Pr[wins] ≤ 2 ^ (-(κ : ℤ)) :=
  (x, C, μ) ← receive
  require Authorized C x
  (mpk, msk) ← Setup
  sk ← KeyGen msk C
  ct ← Enc mpk x μ
  μ' ← Dec sk C ct
  wins if μ' ≠ μ
```

`PrWinsLe.of_forall_inputs` (in `Vocab/Lemmas`) reduces such a requirement to every input
separately: if the script after the `receive` is closed (`Prog.Closed`: only sampling, algorithm
calls, `send`, `require` and an end), then

```lean
(∀ b, (no require fails at b) → Pr[the rest at b wins] ≤ ε) → PrWinsLe ops (Prog.recv k) input ε
```

for `0 ≤ ε`. (The converse also holds, since every input is the output of some machine; it is not
needed by provers and is not formalized.) Sending something before the `receive` (for example
`mpk`) states adaptive correctness instead, and the difference is visible in the script.

Other lemmas for provers in `Vocab/Lemmas`:

* `PrWinsLe.of_two_rounds`: for a game "receive; …; send; receive; …" (as Attack Game 7.5 of
  `EpsPUF`), a bound for every first message `w` and every law `ν` of the second message given
  the words sent in between (`twoRoundEnd`) gives the bound against every adversary;
  `winProb_le_of_mixture` is the general step (the end of a run is a mixture).
* `run_recv_congr`, `run_recv_final` and `advantage_eq_zero`: two worlds that, after the
  adversary's message, run alike give advantage `0`; `IndistAt.of_advantage_eq_zero` and
  `IndistAt.of_prGuessLe_zero` turn this into an asymptotic requirement (perfect security gives
  semantic security, `Cipher.props_of_laws`).
* Unfolding lemmas (`Prog.advance_*`, `Prog.drain_*`, `decode_word`) and closedness lemmas
  (`Prog.closed_*`) for scripts written by the macros.

## 5. Primitives

### 5.1 `sigaba primitive`

```lean
/-- Predicate encryption (BTVW17, Section 3.2). -/
sigaba primitive PE (U : ℕ → Universe) (κ q qk : ℕ → ℕ) (target : Growth) where
  given (unary n, unary κ, U.desc)

  algorithms
    Setup  ()                                  → (mpk, msk : Word)  random  × 1
    KeyGen (msk : Word, C : Word)              → (sk : Word)        random  × qk
    Enc    (mpk : Word, x : U.Attr, μ : U.Msg) → (ct : Word)        random  × q
    Dec    (sk : Word, C : Word, ct : Word)    → (μ : U.Msg)                × q
    Eval   (C : Word, x : U.Attr)              → (b : Bool)                 × 0

  def Authorized (C : Word) (x : U.Attr) := Eval C x returns true

  requirement Correct : Pr[wins] ≤ 2 ^ (-(κ : ℤ)) :=
    …

  requirement AttributeHiding : indistinguishable at target :=
    simulator Sim (mpk : Word) → (ct : Word)
    x ← receive
    (mpk, msk) ← Setup
    send mpk
    oracle KeyGen (C : Word) := require ¬ Authorized C x; KeyGen msk C
    μ ← receive
    ct ← if real then Enc mpk x μ else Sim mpk
    send ct

  requirement Expressive := ∀ r, ∃ C, ∀ x, Authorized C x ↔ U.req r x
```

Rules:

* **Index.** The family index is `n`. A binder whose type is `ℕ → _` (a schedule) stands for its
  value at `n` inside the block (`κ` means `κ n`, `U.Attr` means `(U n).Attr`).
* **`given t`**: the tuple every algorithm receives first and the adversary receives as input:
  for a tuple `(a, b, …)`, `encodeTuple [encode a, encode b, …]`, otherwise `encode t`. Arguments not mentioned (here `q`, `qk`, `target`) are given to no one.
* **Algorithm table.** `Name (inputs) → (outputs) [random] × k`. Untyped variables are `Word`.
  Deterministic unless `random`. In scripts, `Name a b …` is a call (`AlgCall`) whose outputs are
  read as the tuple of the declared output types.
* **Cost** is fixed by the table: `Σ_a k_a · time(a) + Σ_{k_a > 0} descLen(a)`. Algorithms with
  `× 0` (here `Eval`, which only gives predicates their meaning) are not charged.
* **`def f binders := e`**: a local definition, usable in every requirement. `c returns v` states
  that the deterministic call `c` returns `v` (`AlgCall.Returns`).
* **Requirements**: `requirement N : <form> := <script>`, or `requirement N := <Lean Prop>`; a plain
  proposition is required at every `n`.

Expansion: `PE.Alg` (constructors named as in the table) with `DecidableEq` and `Fintype`,
`PE.sig`, `PE.Req` (constructors named after the requirements), and
`PE (binders) : Primitive := PrimitiveSpec.toPrimitive { … }`. `#sigaba_show PE` prints the block.

### 5.2 The target growth is a primitive argument

All submissions to one primitive are ranked by cost under the same requirements, so the target
cannot depend on the submission. It stays an **argument** so that one definition serves several
problems: `PE U κ q qk growth(2 ^ n)` and `PE U κ q qk growth(n ^ 4)` (fine-grained) are two
primitives with separate standings. A target relative to the honest cost of the submission is not
expressible, by design.

## 6. Assumptions

### 6.1 `sigaba assumption`

An assumption is a game at **concrete parameters**, with no algorithms, no index and no strength
(from `SigabaNeoStd/Lattices/ModuleLWE.lean` and `RingLWE.lean`):

```lean
/-- Decision Module-LWE: tell `(A, A·s + e)` from a uniform pair `(A, u)`. -/
sigaba assumption Game (p : Params) : indistinguishable :=
  s ← secretLaw p
  A ← $ Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q)
  e ← errorLaw p
  u ← $ (Fin p.m → Fin p.N → ZMod p.q)
  send (Cslib.Crypto.ModuleLWE.encodeSample
    (A, if real then Cslib.Crypto.ModuleLWE.sample A s e else u))

/-- Search Module-LWE: recover the secret `s` (as `encodeSecret s`) from `(A, A·s + e)`. -/
sigaba assumption SearchGame (p : Params) : wins :=
  s ← secretLaw p
  A ← $ Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q)
  e ← errorLaw p
  send (Cslib.Crypto.ModuleLWE.encodeSample (A, Cslib.Crypto.ModuleLWE.sample A s e))
  w ← receive
  wins if w = encodeSecret s

/-- Decision Ring-LWE: decision Module-LWE at rank `1`. -/
sigaba assumption Game (p : Params) := ModuleLWE.Game p.toModule
```

* The form is `indistinguishable` or `wins`; the result is an `AssumptionGame`.
* A specialization is an application with the fixed values visible.
* **Restriction:** the core's `Problem` is non-interactive, so an assumption script has no
  oracles, `require` or simulator; a decision game receives nothing, and a search game receives
  one answer after its last `send`. `AssumptionGame.problem` maps the game to the core's `Problem`:
  the instance is the word sent if the script sends one, otherwise the tuple of the words sent;
  for a search game, a word is a solution when the rest of the script surely wins with it.
  `AssumptionGame.law real` and `AssumptionGame.searchLaw` are the instance laws, so a registration
  such as `ModuleLWE.decision` states its laws as `(Game p).law true` and recovers explicit forms
  by theorems (`ModuleLWE.realLaw_eq`). Interactive assumptions stay in plain Lean until the
  core's `Problem` is generalized to games (a separate, trusted change).

### 6.2 `sigaba register`

```lean
sigaba register ToyLWE.registered (κ : ℕ)
  strength growth(2 ^ (0.292 * n))
  at size n := ToyLWE (2 * n) n (n ^ κ + 2)
```

expands to `register ℕ (fun κ n => …) (fun κ => …) : Assumption`: the shape binder (optional) and
the size `n` select the game; the strength may depend on the shape. For a generic shape type, use
`register` directly (as `ModuleLWE.registered` does).

### 6.3 `sigaba model claim`

A model claim is an assumption stated in an idealized oracle model (core: `ModelClaim`). Its game
is proved hard in the model, and each proposed implementation of the oracles receives the
instantiated game as an attackable assumption. From `SigabaNeoStd/Foundations/MerklePuzzle.lean`:

```lean
/-- The random-oracle model: a uniform table `Point n → Tag n`, queried on encoded points. -/
noncomputable abbrev model (n : ℕ) : OracleModel 1 :=
  DSL.randomOracle (Point n) (Tag n) (decode n) List.ofFn

sigaba model claim claim (M : ℕ → Fin 1 → Machine) with 1 oracles
  model at size n := model n
  game at size n : wins := challenge n
  implementation at size n := M n
  strength growth(n ^ 2)
  proof model_hard
```

* Every item is required, once each. Each item starts a line, and its term continues only to the
  right of that line's first column.
* `model at size n := O`: the oracle model at size `n` (`OracleModel k`). `DSL.randomOracle D C
  dec enc` is a uniformly random function `D → C`, shared by the challenger and the attacker; a
  query word `w` is answered with `enc (H (dec w))`. It is labelled well studied.
* `game at size n : wins := c` is the search game `.search c`, where `c` is an oracle program
  producing the instance and its solution set. `: indistinguishable := g` is the decision game
  `.decision (g true) (g false)`. The challenger is an `OracleProgram k` written as a Lean `do`
  block: scripts (§3) have no queries to a model oracle.
* `implementation at size n := M`: the machines that replace the oracles in the attackable
  assumption (`ModelClaim.assumption`).
* `strength t`: the claimed growth; `proof h`: the proof that the game is hard at `t` in the model
  (`HardGame (fun n => (game n).gain (model n)) t`).
* The shape is `Unit`.

## 7. What the script language does not express

| Not expressible | Example | Instead |
| --- | --- | --- |
| Simulators that depend on the adversary (`∀ A ∃ Sim`) or rewind it | zero knowledge with non-black-box simulators, rewinding extractors | `requirement N := <Lean Prop>` |
| Several adversaries that must not communicate | split-state leakage | `requirement N := <Lean Prop>` |
| Properties that are not about a game | expressiveness, size bounds | `requirement N := <Lean Prop>` |
| Targets relative to the honest cost | "`T^4` for the implementation's `T`" | not expressible (§5.2) |
| Interactive assumptions | one-more DL | plain Lean (§6.1) |
| Challengers that query a model oracle | Merkle's puzzle | an `OracleProgram` in `sigaba model claim` (§6.3) |

## 8. Review aids

* `#sigaba_show X` prints the block that defined `X` (primitives).
* Every statement has exactly one documented expansion (§3.2); `Prog` and `Body` are plain
  inductives, so `#print` of a generated declaration shows the script as constructors.

## 9. Status and next steps

Done:

1. The library, platform changes, `Encoding`, `Prog`/`Body` and the interpreter, the four
   requirement forms, growth literals, `sigaba assumption`, `sigaba register`.
2. `sigaba primitive` (given tuple, algorithm table with the cost column, `def`s, `returns`,
   requirements, `require`), and the prover lemmas of §4.4.
3. Oracles with logs, `memo`, `limit`, `close`; `simulator`.
4. `SigabaNeoStd` imports the DSL. Written in it: `ShannonCipher`, `Cipher`
   (`Foundations/Cipher.lean`); `EpsUHF`, `UHF`, `MultiQueryUHF`, `EpsDUF`, `EpsPUF`
   (`Foundations/UHF.lean`); the Module-LWE, Ring-LWE, LWE and circular Ring-LWE games and their
   `decision`/`search` registrations. Ported proofs: the one-time pad (`OTP.lean`), `H_poly` and
   `H'_xpoly` (`PolyHash.lean`, `PolyUHF.lean`), the lattice instantiations.
5. Model claims (`sigaba model claim`, `DSL.randomOracle`); `Foundations/MerklePuzzle.lean` is
   written in it, with its proofs unchanged apart from one `rfl` lemma for the oracle's handler.
6. `AdvancedEncryption/PE.lean` defines `PredicateEncryption` in the DSL. The earlier experiments
   are kept as plain definitions in `PE/Experiment.lean`, and two agreement files connect them:
   * `PE/Agreement.lean`: `Correct` gives the correctness requirement, `Expressive` gives
     expressiveness, and the cost of the table equals the earlier cost when every count is
     positive.
   * `PE/AgreementHiding.lean`: the earlier indexed attribute hiding (with a separate
     distinguisher of the outputs `(x, μ, α)`) gives the DSL requirement. Both games are images of
     one shared run. The adversary's guess is read off the output by a finite-automaton
     distinguisher (`SigabaNeoStd/Machines/Scan.lean`), whose cost is linear in the adversary's
     time and is absorbed by the coefficient slack.

   The submissions (`PE/GrowingBranchingProgram.lean` and the files that use it) prove the DSL
   primitive through these theorems.

Next:

* `sigaba-problem-author` should write every new primitive and assumption in the DSL.
