# Asymptotic costs and strengths

## One resource expression

[Size](../SigabaNeo/Trusted/Size.lean) is an indexed family. The default
`SigabaNeo.Size` describes exact natural numbers. Port widths, loop counts and
certified NAND counts all use this interpretation. A closed expression can be
evaluated at a particular index with `e.evalNat κ`. A free variable gives
`none` until it is substituted. Use `e.eval κ env` for a supplied environment.
`Size.evalNat_sound` proves that a successful closed evaluation agrees with
every environment.

`Size .bound` describes the leading term of the logarithm of a growing
resource. Its index keeps coefficient slack out of circuit dimensions. The
[bound operations](../SigabaNeo/Trusted/Size/Bound.lean) cover rational
exponents, signed slack, and reindexing a parameter with `Subst`.
The DSL writes these bounds as `growth(...)`. The separate notation
`size(...)` specifies the parameter substitution of a premise.

With `SigabaNeoStd.Circuit.Asymptotic` imported, `Size.toBound?` projects
an exact expression through its certified normal form. It returns the leading
bound for a positive polynomial degree, a squared logarithm in the exponent,
or a positive rational power in the exponent. It preserves an existing bound.
A constant, a pure power of the logarithm, and expressions outside the supported
normal form give `none`. A bound such as `2^(κ / log₂ κ)` can be written
directly even when the exact comparator cannot normalize that expression.

```lean
import SigabaNeoStd.Circuit.Asymptotic
import SigabaNeoDSL.Syntax.Size

open SigabaNeo
open SigabaNeo.Size (kappa pow2 nthRoot)

#guard (kappa ^ 2).evalNat 128 == some 16384
#guard (kappa ^ 2).compareAsymptotic (3 * kappa ^ 2) == some .lt
#guard (kappa ^ 2).compareGrowth (3 * kappa ^ 2) == some .eq
#guard (pow2 (nthRoot 2 kappa)).compareGrowth (growth(2 ^ (κ ^ (1/2)))) == some .eq
```

[The projection proof](../SigabaNeoStd/Circuit/Asymptotic/Bound.lean)
`Size.toBound?_sound` shows that for every positive ε and every sufficiently
large κ, `t.bound (-ε) κ ≤ e.evalK κ ≤ t.bound ε κ` whenever
`e.toBound? = some t`. A strict `Size.compareGrowth` result for two
integer expressions implies strict eventual order. A tie permits
different lower terms and polynomial prefactors. The [NAND
comparison](CIRCUIT.md#certified-comparison-of-cost-functions) uses
`Size.compareAsymptotic` to retain these differences.
`Circuit.HasNandCosts.costLe` transfers a projected bound to the actual work
of a certified row.

## Leading bounds

The constructor `Size.exponential c d e hc hg` records the following relation.

```text
log₂ f(λ) = (c + o(1)) · λ^d · (log₂ λ)^e
```

The parameters are rational. The proof `hc` gives `c > 0`, and `hg` gives
`d > 0` or `d = 0 ∧ e > 0`. Thus `T.scale λ = λ^d · (log₂ λ)^e` tends to infinity.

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

**Granularity.** Two functions admitting leading bounds get the same bound exactly when their `log₂` agree up to a
factor `1 + o(1)`. So:

* polynomial costs keep their degree; constant factors and powers of `log λ` are ignored;
* exponential costs keep the leading term of the exponent with its constant: `2^{0.292 λ}` and
  `2^{λ}` differ, while polynomial factors and lower-order terms of the exponent are ignored.

Ignoring powers of `log λ` in the polynomial regime costs little: they mostly reflect the model of
computation (see [Model of computation](#model-of-computation)). Submission metrics are finer:
their orders keep the power of `log κ` ([CIRCUIT.md](CIRCUIT.md#costs)).

**Rationals.** Exponents are rational, so comparisons are decidable. An irrational constant is
rounded to the safe side: down in a strength, up in an attack or a cost.

## Costs

Algorithms, attackers and reductions are all circuit programs (`Program ops`,
[Program.lean](../SigabaNeo/Trusted/Program.lean)): one algorithm of an implementation circuit at one
index ([CIRCUIT.md](CIRCUIT.md)). The cost of a program is defined on the circuit; there is no separate
machine model and no compiler theorem to relate to it.

* `Program.cost` is `1` plus the description length of the circuit, including the bound `Impl.size`
  on the machine of every Component implementation it calls, plus the exact work: the exact number of
  steps of every Component call (`Impl.steps`, proved per implementation) at the sizes evaluated at `κ`,
  plus the glue of the circuit, every loop at its full count.
* `Program.costWith c` adds the charges of the oracle queries (`Program.queryCost`): each oracle
  node pays the largest charge `c` of a query of at most its number of bits.

Submitted algorithms are not measured by `Program.cost`. Their metrics `W`, `L` and `S` are size
expressions in `κ` computed from the circuit, the `cost` expression of each implementation plus glue,
and their orders `Θ(κ^d (log₂ κ)^e)` come from `Size.order`, proved sound
([CIRCUIT.md](CIRCUIT.md#costs)). A submission declares none of them.

Asymptotic objects have **one program per `λ`**:

* an implementation is a family `ℕ → Impl sig`;
* an attacker is a family `A : ℕ → Program`.

Their costs are functions `ℕ → ℕ`, and statements about them are theorems proven for a family
written as a Lean function of `λ`. A family `f` has cost at most `T` when

```lean
def CostLe (f : ℕ → ℕ) (T : Size .bound) : Prop :=
  ∀ ε > 0, ∀ᶠ λ in atTop, (f λ : ℝ) ≤ 2 ^ ((T.c + ε) * T.scale λ)
```

**Non-uniformity.** The programs `A λ` need not come from one circuit. A table hard-wired into
`A λ` is paid for in the description length of its circuit, but the work that built it is not. Against a fixed public function,
time-space trade-offs therefore apply, and they can shrink a polynomial gap. The standard
countermeasure is a salt drawn by the game as part of the instance.

## Hardness of problem families

A `Problem` is what an attacker is given: two laws on encoded instances (decision; the gain is the
squared advantage) or a law on instances with their solution sets (search; the gain is the success
probability). Hardness is stated for a family `P : ℕ → Problem`, in the ratio form `cost / gain`:

```lean
/-- Every attacker has cost / gain ≥ 2^{(T.c − ε) · T.scale λ}, for every ε > 0 and all large λ. -/
def Hard (P : ℕ → Problem) (T : Size .bound) : Prop :=
  ∀ ε > 0, ∀ᶠ λ in atTop, ∀ A : Program,
    2 ^ ((T.c - ε) * T.scale λ) * (P λ).gain A ≤ A.cost

/-- For every ε > 0, one family with cost / gain ≤ 2^{(T.c + ε) · T.scale λ} at infinitely many λ. -/
def Broken (P : ℕ → Problem) (T : Size .bound) : Prop :=
  ∀ ε > 0, ∃ A : ℕ → Program, ∃ᶠ λ in atTop,
    0 < (P λ).gain (A λ) ∧ ((A λ).cost : ℝ) ≤ 2 ^ ((T.c + ε) * T.scale λ) * (P λ).gain (A λ)

theorem Broken.not_hard : Broken P T → T < U → ¬ Hard P U
theorem Hard.mono : Hard P U → T ≤ U → Hard P T
```

Constant factors need no explicit constant: they disappear in the `ε` slack, since `T.scale λ`
tends to infinity. Quantifying over all programs at each `λ` is the same as quantifying over all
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
  /-- The claimed strength of each shape, as a `Size .bound` in `n`. -/
  H : Shape → Size .bound

def Assumption.HardAt (a : Assumption) (θ : a.Shape) (T : Size .bound) : Prop := Hard (a.problem θ) T
def Assumption.Holds (a : Assumption) : Prop := ∀ θ, a.HardAt θ (a.H θ)
def Assumption.Attack (a : Assumption) (θ : a.Shape) (T : Size .bound) : Prop := Broken (a.problem θ) T
```

`H θ` is a strength as a function of the assumption's own size `n`, not of `λ`: `H θ = (c, 1, 0)`
claims that at shape `θ` and size `n`, every attacker has `cost / gain ≥ 2^{(c − o(1)) n}`. Every
`Size .bound` tends to infinity, so every claim says that the problem gets harder as `n` grows. An
assumption with several parameters fixes their relations in the shape, so that one size `n`
remains. The `Registry` holds the registered assumptions by name, with their shapes and problems,
which never change. The harness owns the current strengths,
`R.Strength := (n : R.Name) → R.Shape n → Size .bound`.

**Update rule.** Cryptanalysis AI proves `a.Attack θ T` for some `T < H θ`. Here `T` is a
`Size .bound` in `n`, the cost of the attack, not a parameter: the attack is cheaper than the claim
asymptotically. The harness then sets
`H θ := T`. Strengths only go down. By `Broken.not_hard`, no true claim is lost. An attack that
improves only lower-order terms (`T = H θ`) lowers nothing. An attack that works only at infinitely
many sizes (say, even `n`) still lowers `H θ`, which is then conservative at the other sizes.

## Primitives, submissions and `Spec`

**Primitive.** A primitive specifies algorithm signatures and propositions about implementation families. Each computational security proposition fixes its required
strength, for example `(1, 1, 0)` for `λ` bits. Submissions to the same primitive are compared
under the same propositions.

**Premises.** A submission chooses the size of each assumption as a function of `λ`:

```lean
/-- n(λ) = ⌈α · λ^k · (log₂ λ)^m⌉, with α > 0, k > 0. -/
structure Subst where
  α k m : ℚ

def Size.substBound (T : Size .bound) (σ : Subst) (r : ℚ) (hr : 0 < r)
    (hc : (r : ℝ) ≤ T.substCoeff σ) : Size .bound

theorem Hard.subst (h : Hard P T) (σ : Subst) (r hr hc) :
    Hard (fun n => P (σ.eval n)) (T.substBound σ r hr hc)
```

This turns a strength in `n` into a strength in `λ`. For example, `H θ = (c, 1, 0)` (that is,
`2^{c n}`) with `n = 2λ` gives `2^{2c λ}`, the `Size .bound` `(2c, 1, 0)` in `λ`. In general,
`(α λ^k (log λ)^m)^d = α^d λ^{kd} (log λ)^{md}`, and `log₂ n = k log₂ λ (1 + o(1))` gives
`(log₂ n)^e = k^e (log₂ λ)^e (1 + o(1))`; the factor `1 + o(1)` is absorbed by the `o(1)` of
`Size .bound`. The leading constant `α` matters: with an exponential strength, `n = 3λ` and `n = λ` give different
exponents. The same formula covers polynomial strengths: `λ^a` is `(a, 0, 1)`, and `n = λ^k` gives
`(a·k, 0, 1)`. Powers `α^d`, `k^e` that are irrational are rounded down with a certified rational
bound.

A premise is `(n, θ, σ, T)`: the registered assumption `n` at shape `θ`, sized by `σ`, is needed
at strength `T` in `λ`. It holds when `Hard (fun λ => problem n θ (σ.eval λ)) T`, and it is valid
at the current strengths when `(H n θ).covers σ T`. For equal scale exponents this check raises both positive coefficients to the product of the exponent denominators, leaving an exact rational comparison. `Size.covers_iff` proves equivalence with the existence of a sufficient certified rational rounding. The harness rechecks validity whenever it
lowers a strength.

**Submission.** The oracles used, an implementation circuit and the premises of each proposition.
No cost is declared.

```lean
def Spec (P : Primitive) (R : Registry) (u : Submission P R) : Prop :=
  (u.circuit.Valid ∧ u.Matches ∧ u.Realized) ∧ ∃ h : u.Deterministic,
    ∀ i, (∀ d ∈ u.deps i, d.Holds) →
      ∀ I, u.oracle.Holds I → P.prop i u.oracle (u.impl h) I
```

`Spec` never mentions the current strengths, so it stays proven when they are lowered. The
standings compare certified NAND cost functions with `Submission.score` in the
chosen algorithm order. Assumption strengths use `Size .bound`.

The DSL theorem `U : U.target` also proves initial premise validity. Its target is
`Submission.Goal P X.assumptions U.data`, where `X` is the named problem and `P` is
the primitive with all remaining holes filled. Later changes to a registry affect
eligibility without changing the original theorem.

## Oracle models

A problem lists allowed oracle instances. A submission selects among them. Its algorithms
and the game's adversary can query public operations on a shared history. Each requirement
is quantified over all implementations satisfying the oracle properties. A reduction to an
oracle-free assumption must account for its own simulation. See [the DSL](DSL.md#7-oracles)
and the [one-bit Regev implementation](../SigabaNeoStd/Lattices/PKE/README.md).

## Attacks are proven

Only attacks proven in Lean (`Broken`) lower strengths. An attack whose analysis rests on a
heuristic lowers nothing until its cost bound is proven.

## Model of computation

The reported degrees and exponent coefficients refer to circuit programs: Component implementations are
multi-tape machines with proved exact step counts, and the circuit adds its glue.
A simulation with polynomial overhead can change either number. For example, a simulation taking
time `T²` doubles a polynomial degree and also doubles the leading coefficient of an exponential
cost. Transferring a ranking to another model requires bounds for the simulations of the algorithms
being compared. An oracle-query bound counts calls under the access rules of that model.

## Implementation

The trusted modules `Size`, `Size.Bound`, `Assumption`, `Oracle`, `Program`, `Primitive`, `Submission` and
`Benchmark` implement these definitions, with the circuit language under `Trusted/Circuit`.
`Size.covers` decides premise comparisons, `Registry.lower` takes a proof of a strictly cheaper
attack, and `Spec.prop_of_valid` discharges each valid premise using the updated registry claims.
In the local harness, `Standings.recordAttack` lowers the entry when the certificate improves it,
and `Standings.ranked` checks eligibility against the resulting schedule. The standard library
includes polynomial-modulus LWE.

## Limits

* Some unbounded functions grow too slowly to admit a leading bound of this form.
* `Size.order` certifies polynomial and polylogarithmic orders for component
  diagnostics. `Size.compareAsymptotic` also covers the exponential terms
  listed in the [circuit guide](CIRCUIT.md#certified-comparison-of-cost-functions).
  A missing exact key makes the selected asymptotic objective unavailable.
