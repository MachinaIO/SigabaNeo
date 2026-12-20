# Asymptotic costs and strengths: design note

The core definitions live under `SigabaNeo/Trusted/`. The implementation status of the examples is listed below.

Sigaba-Neo compares implementations and attacks **asymptotically** in the security parameter `λ`.
The comparison is fine-grained: it keeps the degree of a polynomial and the leading term of an
exponent, constant included, and ignores everything of lower order. The aim is to compare
implementations measured by the same yardstick, where the differences of interest are large (for
example between constructions of iO). Absolute running times are out of scope.

## Growth

Every cost and every strength is a `Growth`, a description of `log₂` of a function of `λ`:

```lean
/-- log₂ f(λ) = (c + o(1)) · λ^d · (log₂ λ)^e.
    Requires c > 0, and either d > 0 or (d = 0 and e > 0), so that the right side tends to infinity. -/
structure Growth where
  c d e : ℚ

/-- λ^d · (log₂ λ)^e: the exponent without its constant `c`. -/
noncomputable def Growth.scale (T : Growth) (λ : ℕ) : ℝ
```

So `2^{c · T.scale λ}` is the function `T` describes: `(3, 0, 1)` gives `2^{3 log₂ λ} = λ^3`, and
`(0.292, 1, 0)` gives `2^{0.292 λ}`. The variable is whatever the family is indexed by: `λ` for a
scheme, the size `n` for an assumption.

| Quantity | `(c, d, e)` |
| --- | --- |
| `λ^3` (any constant factor, any power of `log λ`) | `(3, 0, 1)` |
| `2^{0.292 λ}` | `(0.292, 1, 0)` |
| `2^{λ}` | `(1, 1, 0)` |
| `2^{√λ}` | `(1, 1/2, 0)` |
| `λ^{log₂ λ}` | `(1, 0, 2)` |
| `L[1/3, r]` | `(r', 1/3, 2/3)`, `r'` a rational rounding of `r` |

**Order.** `T < U` when `(T.d, T.e, T.c)` is lexicographically smaller than `(U.d, U.e, U.c)`. The
order is total and decidable, so the harness compares strengths and costs mechanically.

**Granularity.** Two functions get the same `Growth` exactly when their `log₂` agree up to a
factor `1 + o(1)`. So:

* polynomial costs keep their degree; constant factors and powers of `log λ` are ignored;
* exponential costs keep the leading term of the exponent with its constant: `2^{0.292 λ}` and
  `2^{λ}` differ, while polynomial factors and lower-order terms of the exponent are ignored.

Ignoring powers of `log λ` in the polynomial regime costs little: they mostly reflect the machine
model (see [Machine model](#machine-model)).

**Rationals.** Exponents are rational, so comparisons are decidable. An irrational constant is
rounded to the safe side: down in a strength, up in an attack or a cost.

## Costs

The cost of a machine is `Machine.cost = time + descLen` (`SigabaNeo/Trusted/Machine.lean`): its
clock plus the length of its transition table. It is a natural number for each concrete machine.
Asymptotic objects have **one machine per `λ`**:

* an implementation is a family `ℕ → Impl sig`;
* an attacker is a family `A : ℕ → Machine`.

Their costs are functions `ℕ → ℕ`, and statements about them are theorems proven for a family
written as a Lean function of `λ`. A family `f` has cost at most `T` when

```lean
def CostLe (f : ℕ → ℕ) (T : Growth) : Prop :=
  ∀ ε > 0, ∀ᶠ λ in atTop, (f λ : ℝ) ≤ 2 ^ ((T.c + ε) * T.scale λ)
```

**Non-uniformity.** The machines `A λ` need not come from one program. A table hard-wired into
`A λ` is paid for in `descLen`, but the work that built it is not. Against a fixed public function,
time-space trade-offs therefore apply, and they can shrink a polynomial gap. The standard
countermeasure is a salt drawn by the game as part of the instance.

## Hardness of problem families

A `Problem` is what an attacker is given: two laws on encoded instances (decision; the gain is the
squared advantage) or a law on instances with their solution sets (search; the gain is the success
probability). Hardness is stated for a family `P : ℕ → Problem`, in the ratio form `cost / gain`:

```lean
/-- Every attacker has cost / gain ≥ 2^{(T.c − ε) · T.scale λ}, for every ε > 0 and all large λ. -/
def Hard (P : ℕ → Problem) (T : Growth) : Prop :=
  ∀ ε > 0, ∀ᶠ λ in atTop, ∀ A : Machine,
    2 ^ ((T.c - ε) * T.scale λ) * (P λ).gain A ≤ A.cost

/-- For every ε > 0, one family with cost / gain ≤ 2^{(T.c + ε) · T.scale λ} at infinitely many λ. -/
def Broken (P : ℕ → Problem) (T : Growth) : Prop :=
  ∀ ε > 0, ∃ A : ℕ → Machine, ∃ᶠ λ in atTop,
    0 < (P λ).gain (A λ) ∧ ((A λ).cost : ℝ) ≤ 2 ^ ((T.c + ε) * T.scale λ) * (P λ).gain (A λ)

theorem Broken.not_hard : Broken P T → T < U → ¬ Hard P U
theorem Hard.mono : Hard P U → T ≤ U → Hard P T
```

Constant factors need no explicit constant: they disappear in the `ε` slack, since `T.scale λ`
tends to infinity. Quantifying over all machines at each `λ` is the same as quantifying over all
families, so `Hard` covers non-uniform attackers.

A fine-grained gap is a `Hard` statement too. A gap of `λ^3` over an honest cost `λ^1` reads
`Hard P (4, 0, 1)`: an attacker spending `λ^2` has gain about `λ^{-2}` at most. Fine-grained
schemes usually cannot promise negligible gain below the gap (in Merkle puzzles, an attacker that
stops early still succeeds in proportion to its work), so the ratio form is the general one.

## Assumptions, the registry and attacks

```lean
structure Assumption where
  /-- Shapes of parameter families, for example `κ` in `q = n^κ`. -/
  Shape : Type
  /-- The problem at each shape and size `n`. -/
  problem : Shape → ℕ → Problem
  /-- The claimed strength of each shape, as a `Growth` in `n`. -/
  H : Shape → Growth

def Assumption.HardAt (a : Assumption) (θ : a.Shape) (T : Growth) : Prop := Hard (a.problem θ) T
def Assumption.Holds (a : Assumption) : Prop := ∀ θ, a.HardAt θ (a.H θ)
def Assumption.Attack (a : Assumption) (θ : a.Shape) (T : Growth) : Prop := Broken (a.problem θ) T
```

`H θ` is a strength as a function of the assumption's own size `n`, not of `λ`: `H θ = (c, 1, 0)`
claims that at shape `θ` and size `n`, every attacker has `cost / gain ≥ 2^{(c − o(1)) n}`. Every
`Growth` tends to infinity, so every claim says that the problem gets harder as `n` grows. An
assumption with several parameters fixes their relations in the shape, so that one size `n`
remains. The `Registry` holds the registered assumptions by name, with their shapes and problems,
which never change. The harness owns the current strengths,
`R.Strength := (n : R.Name) → R.Shape n → Growth`.

**Update rule.** Cryptanalysis AI proves `a.Attack θ T` for some `T < H θ`. Here `T` is a
`Growth` in `n`, the cost of the attack, not a parameter: the attack is cheaper than the claim
asymptotically. The harness then sets
`H θ := T`. Strengths only go down. By `Broken.not_hard`, no true claim is lost. An attack that
improves only lower-order terms (`T = H θ`) lowers nothing. An attack that works only at infinitely
many sizes (say, even `n`) still lowers `H θ`, which is then conservative at the other sizes.

## Primitives, submissions and `Spec`

**Primitive.** A primitive specifies algorithm signatures, propositions about implementation families,
and a cost function at each `λ`. Each computational security proposition fixes its required
strength, for example `(1, 1, 0)` for `λ` bits. Submissions to the same primitive are compared
under the same propositions.

**Premises.** A submission chooses the size of each assumption as a function of `λ`:

```lean
/-- n(λ) = ⌈α · λ^k · (log₂ λ)^m⌉, with α > 0, k > 0. -/
structure Subst where
  α k m : ℚ

def Growth.subst (T : Growth) (σ : Subst) (r : ℚ) (hr : 0 < r)
    (hc : (r : ℝ) ≤ T.substCoeff σ) : Growth

theorem Hard.subst (h : Hard P T) (σ : Subst) (r hr hc) :
    Hard (fun n => P (σ.eval n)) (T.subst σ r hr hc)
```

This turns a strength in `n` into a strength in `λ`. For example, `H θ = (c, 1, 0)` (that is,
`2^{c n}`) with `n = 2λ` gives `2^{2c λ}`, the `Growth` `(2c, 1, 0)` in `λ`. In general,
`(α λ^k (log λ)^m)^d = α^d λ^{kd} (log λ)^{md}`, and `log₂ n = k log₂ λ (1 + o(1))` gives
`(log₂ n)^e = k^e (log₂ λ)^e (1 + o(1))`; the factor `1 + o(1)` is absorbed by the `o(1)` of
`Growth`. The leading constant `α` matters: with an exponential strength, `n = 3λ` and `n = λ` give different
exponents. The same formula covers polynomial strengths: `λ^a` is `(a, 0, 1)`, and `n = λ^k` gives
`(a·k, 0, 1)`. Powers `α^d`, `k^e` that are irrational are rounded down with a certified rational
bound.

A premise is `(n, θ, σ, T)`: the registered assumption `n` at shape `θ`, sized by `σ`, is needed
at strength `T` in `λ`. It holds when `Hard (fun λ => problem n θ (σ.eval λ)) T`, and it is valid
at the current strengths when `(H n θ).covers σ T`. For equal scale exponents this check raises both positive coefficients to the product of the exponent denominators, leaving an exact rational comparison. `Growth.covers_iff` proves equivalence with the existence of a sufficient certified rational rounding. The harness rechecks validity whenever it
lowers a strength.

**Submission.** The oracles used, an implementation family `impl : ℕ → Impl sig ops`, the
premises of each proposition, and a claimed cost `cost a : CostRate` for each algorithm `a`.

```lean
def Spec (P : Primitive) (R : Registry) (u : Submission P R) : Prop :=
  (∀ i, (∀ d ∈ u.deps i, d.Holds) →
    ∀ I, u.oracle.Holds I → P.prop i u.oracle u.impl I) ∧
  ∀ a, CostRate.Matches (u.algCost a) (u.cost a)
```

`Spec` never mentions the current strengths, so it stays proven when they are lowered. Submissions
for the same primitive are ranked (outside the trusted core) by their largest certified tight
algorithm cost. For a growing rate, each
positive slack requires both eventual inequalities at every sufficiently large index. For
`cost a = ⊥`, a certificate supplies a fixed upper bound and eventual positivity (Θ(1)).
`CostRate` extends the cost ranking with this least value. Assumption strengths use `Growth`.

## Oracle models

**Honest implementations never call oracles.** An oracle is always replaced in the implementation
by a concrete machine (its instantiation), so its cost is part of the honest cost automatically.

Oracles appear only in **model proofs**. Anyone, Design AI included, may define an oracle model: a
law of initial oracle states and a stateful handler. Attackers in the model are `Machine ops`,
which run against the handler (`Machine.runWith`). Every query takes steps, so `time` bounds the
number of queries, and a query bound is a cost bound. The oracle state is drawn inside the game,
after the attacker is fixed, so `descLen` cannot store precomputation on it.

A model is used through a **registered claim** about the instantiated scheme:

* The submitter gives one game `G` parameterized by an oracle: `G O` is the game with the ideal
  oracle `O`, and `G M` the game with the instantiation `M` in its place.
* The registration requires a proof of `Hard (G O) T`, with attackers that query `O`.
* What is registered is the assumption that `G M` has strength `T`. Its problem is the oracle-free
  game `G M`, and Cryptanalysis AI lowers it by attacking `G M`.

The structure guarantees that the claim concerns the same game as the model proof. The model proof
is required, so a submitter cannot register the security of its own scheme without one. The claim
is attackable, so a model that is unsound in reality (an ideal VBB obfuscation oracle, say, which
would make iO trivial) does not give a durable strength. This applies to the random oracle model
as well. There are schemes that are secure in the ROM and insecure under every instantiation
(Canetti–Goldreich–Halevi; Goldwasser–Kalai for Fiat–Shamir).

Each model carries a label, well-studied (random oracle, ideal cipher, generic group) or new, so
that results can be filtered by the models they rely on.

## Attacks are proven

Only attacks proven in Lean (`Broken`) lower strengths. An attack whose analysis rests on a
heuristic lowers nothing until its cost bound is proven.

## Machine model

The reported degrees and exponent coefficients refer to the specified multi-tape Turing machine.
A simulation with polynomial overhead can change either number. For example, a simulation taking
time `T²` doubles a polynomial degree and also doubles the leading coefficient of an exponential
clock. Transferring a ranking to another model requires bounds for the simulations of the algorithms
being compared. An oracle-query bound counts calls under the access rules of that model.

## Implementation

The trusted modules `Growth`, `Assumption`, `Oracle`, `Primitive`, `Submission` and `Benchmark`
implement these definitions. `Growth.covers` decides premise comparisons, `Registry.lower` takes a
proof of a strictly cheaper attack, and `Spec.prop_of_valid` discharges each valid premise using
the updated registry claims. In the local harness, `Standings.recordAttack` lowers the entry when the
certificate improves it, and `Standings.ranked` checks eligibility against the resulting schedule.
The standard library includes polynomial-modulus LWE and an
explicit one-time pad. In the Merkle intersection puzzle the honest parties together make at most
`2n` queries. In a domain of size `n²+1`, a clocked machine with time `q` recovers the shared input
with probability at most `2(q+1)/(n²+1)`, counting aborts and false tag matches as failures.
`MerklePuzzle.model_hard` gives a degree-two cost/gain lower bound. The honest parties agree with probability at least 1/8 at each positive index
(`MerklePuzzle.honest_agreement`, from the count of equally likely worlds).

## Open questions

* Some unbounded functions grow too slowly to admit a tight `Growth`. Such costs cannot
  currently receive a certified ranking.
