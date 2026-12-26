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
