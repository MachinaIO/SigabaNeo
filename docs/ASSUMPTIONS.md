# Hardness assumptions and registry strengths

An assumption fixes a type of family shapes, an indexed problem for each shape, and the
initial claimed `Growth` for each shape. In LWE a shape can fix the exponent of a polynomial
modulus. The size index then determines the concrete modulus and dimension. The registry fixes
the parameterization and initial strengths before a submission cites them.

A decision problem gives two distributions on bit strings. Its gain is the squared difference
in acceptance probabilities. A search problem gives a joint distribution on inputs and their
sets of solutions. Its gain is the probability of returning a solution. At each index an
adversary is a clocked machine whose cost includes both its clock and its transition table.

For a growth triple `(c,d,e)`, write `S(n) = n^d (log₂ n)^e`. The assertion `Hard P T`
requires that for each positive ε and all sufficiently large indices, every machine pays at
least `2^((c−ε) S(n))` times its gain. The cross-multiplied inequality includes machines with
zero gain. Machines may vary arbitrarily with the index.

A proof of `Broken P T` supplies, for every positive ε, a family with positive gain and cost
at most `2^((c+ε) S(n))` times its gain at infinitely many indices. `Broken.not_hard` refutes
every strictly higher growth claim. `Registry.lower` requires this proof and a strict
improvement at the named shape. The result updates that entry. The new value is an assumed
lower bound and the proven attack supplies an upper bound. Only the latter follows from the attack.

A premise records the name, shape, size substitution and required strength. The decidable
`Premise.Valid` compares the required strength to the current entry after substitution.
`Premise.hardAt` derives the reindexed hardness proposition from that comparison and the
registry claim. A lowering therefore changes which submissions can use a premise.

Oracle claims use one query program for both experiments. The ideal attacker uses the same
sampled state as the challenger. The instantiated problem runs the challenge with the stated
implementations and admits oracle-free adversaries. Registration through `ModelClaim.assumption`
requires a hardness proof for the ideal game. Hardness after instantiation is the registered
assumption.

See [the asymptotic specification](ASYMPTOTIC.md) for the order, safe rounding and examples.
