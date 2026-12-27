# Hardness assumptions and graph programs

An assumption fixes a type of family shapes and an indexed computational problem (`Problem`) for
each shape. A decision problem gives two distributions on bit strings (`gain` is the squared
difference in acceptance probabilities). A search problem gives a joint distribution on encoded
instances and solution sets (`gain` is the solving probability). At each index `κ`, an adversary is
a graph program (`Program`, [PRIMITIVES.md](PRIMITIVES.md)) whose cost `Program.cost` charges the
graph and IR machine descriptions plus the exact IR step counts and glue ([GRAPH.md](GRAPH.md)).

For a growth triple `(c, d, e)`, write `S(n) = n^d (log₂ n)^e`.
* `Hard P T` asserts that for every `ε > 0` and all sufficiently large `n`, every program `A`
  satisfies `2^((c − ε) S(n)) · gain(n, A) ≤ cost(A)`.
* `Broken P T` supplies, for every `ε > 0`, a program family `A` with positive gain and
  `cost(A_n) ≤ 2^((c + ε) S(n)) · gain(n, A_n)` at infinitely many `n`. By `Broken.not_hard`,
  `Broken P T` refutes `Hard P U` for every `T < U` (`ASYMPTOTIC.md`).

Assumptions never use oracles. Constructions in an oracle model are submissions to a problem that
allows the oracle ([DSL.md](DSL.md), §7).

## Decision LPN

Import [`SigabaNeoStd.Lattices.LPN`](../SigabaNeoStd/Lattices/LPN.lean) and open
`SigabaNeo.Lattices`. The [parameters](../SigabaNeoStd/Lattices/LPN/Parameters.lean)
specify a positive secret dimension `n`, a positive sample count `m` and a real
Bernoulli rate `0 < τ < 1/2`. One uniform secret is used for all rows of a uniform
binary matrix. Each row is followed by its noisy inner product with the secret, or by
an independent uniform bit. The ideal transcript is uniform on `m * (n + 1)` bits.
See [Decision LPN in the Lattice Assumption Zoo](https://latticeassumptionzoo.org/lpn/).

For a fixed natural `C` and a real `δ ∈ (0,1)`, `LPN.inversePower C δ` eventually uses
`n = D`, `m = D^C` and `τ = D^(-δ)`. Two statements use these same distributions.

* `LPN.SubexponentialHard (LPN.inversePower C δ)` expresses the classical hypothesis
  before Theorem 1.1 of *Obfuscation from LPN Alone*. Some real `ε > 0` works for all
  sufficiently large `D`. Boolean circuits with at most `S = 2^(D^ε)` gates have
  absolute distinguishing advantage at most `1/S`. The [full binary basis](../SigabaNeoStd/Crypto/BooleanCircuit.lean)
  counts each constant or two-input Boolean operation as one gate.
* In a Sigaba problem, use
  `DLPN := LPN` with `p := LPN.inversePower C δ κ` and, for example,
  `strength growth(2 ^ (κ ^ (1/3)))`. Equivalently, `LPN.subexponential ε` accepts a
  rational exponent in `(0,1)`. This strength uses the core's slackened bound on
  **squared** advantage relative to graph program cost.

The statements use different resource models. No equivalence or hardness proof is
assumed by Std. See the [registration and encoding tests](../SigabaNeoStd/Tests/DecisionLPN.lean).

## Premises and review

A premise records a family, a shape, a size substitution and the strength required by a
submission. A problem can supply a strength directly. For a schedule implementing
`LedgerManaged`, a problem can also leave the strength to external review. In this case the
submission must specify the strength it uses. See [the DSL guide](DSL.md).

The submission proof is conditional on the declared hardness premises. A successful
`sigaba verify` checks the proof at its declared problem. It does not establish whether the
claimed strengths are justified. The external assumption ledger and its eligibility check
are separate from this graph migration. A caller-approved problem snapshot is also a
separate input, described in [the verification guide](VERIFICATION.md).

The [graph report](GRAPH.md) lists the requirements and their premises alongside the
implementation. See [the asymptotic specification](ASYMPTOTIC.md) for the growth order.
