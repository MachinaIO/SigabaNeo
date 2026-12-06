# AdvancedEncryption

Advanced encryption primitives defined in the form of Sigaba Neo primitives
(`SigabaNeo.Trusted.Primitive`, [../docs/PRIMITIVES.md](../docs/PRIMITIVES.md)). The primitive and its branching-program
specialization are defined in `PE.lean` and `PE/BranchingProgram.lean`. Each construction has
its own module tree, `PE/ExpLUT/` or `PE/RingBTVW/`. Both use `Family/Parameters.lean` for
growing parameters, `Family/Registry.lean` for assumptions, and `Submission.lean` for the
certified implementation. Shared games, gates, branching-program evaluation, public parameter
headers, and polynomial cost environments are in `PE/Utils/`.

| Module | Primitive |
| --- | --- |
| `PE` (`PE.lean`) | predicate encryption, weakly attribute-hiding (ePrint 2017/795, Section 3.2), parameterized by a family and a target growth rate. Correctness at index n is `≥ 1 − 2^{-κ(n)}`. Attribute hiding bounds cost per squared advantage for every positive slack and all sufficiently large indices; predicates are the implementation's (any representation, meaning given by its `Eval`), and must express the universe's required predicates; cost: steps of one `Setup`, `q_k` `KeyGen`, `q` `Enc` and `Dec`, plus each machine's description length |
| `PE.BranchingProgram` (`PE/BranchingProgram.lean`) | predicate encryption for arbitrary branching programs: a 128-bit attribute read as `128 / s` symbols of `s` bits (the width `w` chosen by the submission), programs over 2^14 states (step `i` reads symbol `i`, `z₀ = 0`), authorized iff the last output bit is `0`; one-bit messages. At family index n both the security and correctness parameters are n, with one Setup and n invocations each of KeyGen, Enc and Dec. The algorithms' inputs stay generic: an implementation proves that its predicates express every branching program |

| Implementation | Contents |
| --- | --- |
| `PE.RingBTVW` | Ring-BTVW branching-program predicate encryption with dual-use attribute ciphertexts and box-rejection keys. The growing family has all-index correctness, expressivity and attribute hiding conditional on the registered lattice premises. `Sub.valid_submission` checks the initial premise strengths. |
| `PE.ExpLUT` | Branching-program PE with an expanded lookup table. The modulus bit width grows linearly and the ring degree quadratically with the security index. The family has proofs of correctness, expressivity and attribute hiding under the registered circular Ring-LWE premise. `Sub.valid_submission` checks that the initial strength covers the premise. |
| [Gate utilities](PE/Utils/Gates/) | predicates as NAND straight-line programs; for branching programs on 14-bit states and 8-bit symbols (`BP14`, the problem's `univ w8`) the mux-tree register program `bpRP` (`BPCircuit`: value `evalBool_bpPred`, depth ≤ 478, `633·2^21 − 266` instructions, < 222 slots, all proved without enumeration) and the program word (`BPWord`: `bpLen = 211·2^22`, `tablesOf`, `expressive_bp`) |

Both submissions use the width-eight primitive with target `Growth.linearExponent`.
The registries are [`ExpLUT.Family.registry`](PE/ExpLUT/Family/Registry.lean) and
[`RingBTVW.Family.registry`](PE/RingBTVW/Family/Registry.lean) in the `AdvancedEncryption` namespace. Their registered premises have growth `(7, 1, 0)` for ExpLUT and `(8, 1, 0)` at each
of the two RingBTVW hybrid sample counts. These are hardness assumptions.

With the initial strengths, `PE.initial_ranked_rates` proves that the harness ranks ExpLUT
(degree 19) before RingBTVW (degree 53) across their separate registries.

## Certified implementation costs

At index n, T(n) charges the Setup clock once, each KeyGen, Enc and Dec clock n times, and each machine description once.
Lean proves the following inequalities for every n, with a fixed constant C for each implementation.

| Implementation | Pointwise bounds | Tight total | Lean proof |
| --- | --- | --- | --- |
| ExpLUT | n¹⁹ ≤ T(n) ≤ C(n + 1)¹⁹ | Θ(n¹⁹) | [`Sub.total_cost_bounds` and `Sub.degree_nineteen_spec`](PE/ExpLUT/Submission.lean) |
| RingBTVW | n⁵³ ≤ T(n) ≤ C(n + 1)⁵³ | Θ(n⁵³) | [`Sub.total_cost_bounds` and `Sub.degree_fifty_three_spec`](PE/RingBTVW/Submission.lean) |

The ExpLUT KeyGen length guard has
tight degree 14 and the RingBTVW KeyGen length guard has tight degree 32. Each guard gives
a lower bound for the full public implementation. RingBTVW's public Setup, including
the parameter header and the canonical transition table, costs Θ(n³²):
`Family.public_setup_lower` and `Family.public_setup_degree` give both bounds up to constants.
RingBTVW's public encryption costs Θ(n³⁸). The upper bound tracks the length of each tape.
The lower bound counts the nested loops on the initialized tapes of the same machine
(`Family.Encryption.tight_public_enc`). Key generation builds a unary template of length at least
2n²². Its last doubling contributes at least n⁴⁴ to the public charge
(`Family.honest_literal_lower`). The register evaluator writes a bundle of at least n²² cells.
The final key sum scans it inside nested loops, charging at least n⁵² steps to each
of KeyGen and Dec (`Family.Register.stream_sum_lower`). For the matching upper bound,
`Family.Register.stream_charge` tracks the lengths of individual registers through
both evaluation stages on the actual input tapes. Repeating the degree-52 clock n times gives the submitted total Θ(n⁵³). `Sub.total_cost_bounds` proves the pointwise inequalities for every family index,
and `Sub.degree_fifty_three_spec` certifies the corresponding submission.

ExpLUT's public Setup costs Θ((n + 1)¹⁷).
Its matrix multiplication scans the sampled trapdoor tape through nested loops whose
counters are initialized by the actual family dimensions (`Family.public_setup_lower`).
The encryption clock is O((n + 1)¹⁸) after charging the loader and all four phases on their
initialized tape bounds (`Family.EncDegree.loaded_clock`, `Family.public_encryption_degree`).
ExpLUT's public key generation, encryption and decryption have upper degrees 18, 18 and 17,
respectively. The indexed trapdoor reads during KeyGen give the matching lower bound.
The n KeyGen invocations alone charge at least n(n + 1)¹⁸ steps; the submitted total is Θ(n¹⁹). `Sub.total_cost_bounds` gives the two inequalities
for every index and `Sub.degree_nineteen_spec` certifies this rate for the public submission.
For a single invocation of each algorithm, the total is within a fixed factor of KeyGen alone (`PE.expLUT_key_comparison`).
Together with the RingBTVW lower bound, these estimates
prove that every fixed multiple of the ExpLUT charge is eventually smaller than the
RingBTVW charge at the same primitive parameters (`PE.eventually_expLUT_lt_ringBTVW`).

For each implementation,
`Sub.spec_iff_tight_cost` characterizes certification at a proposed growth rate in terms of
matching bounds on its charged cost. The rankings require this additional proof.

The project requires the core at `..` and shares its packages (`packagesDir = "../.lake/packages"`),
so build the core first:

```bash
lake build                          # at the repository root
cd AdvancedEncryption && lake build
```
