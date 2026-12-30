# Hardness assumptions and `AssumptionLedger`

An assumption fixes a type of family shapes and an indexed computational problem (`Problem`) for
each shape. A decision problem gives two distributions on bit strings (`gain` is the squared
difference in acceptance probabilities); a search problem gives a joint distribution on encoded
instances and solution sets (`gain` is the solving probability). At each index `κ`, an adversary is
a circuit program (`Program`, [PRIMITIVES.md](PRIMITIVES.md)) whose cost `Program.cost` charges the
circuit and Component machine descriptions plus the exact Component step counts and glue ([CIRCUIT.md](CIRCUIT.md)).

For a growth triple `(c, d, e)`, write `S(n) = n^d (log₂ n)^e`.
* `Hard P T` asserts that for every `ε > 0` and all sufficiently large `n`, every program `A`
  satisfies `2^((c − ε) S(n)) · gain(n, A) ≤ cost(A)`.
* `Broken P T` supplies, for every `ε > 0`, a program family `A` with positive gain and
  `cost(A_n) ≤ 2^((c + ε) S(n)) · gain(n, A_n)` at infinitely many `n`. By `Broken.not_hard`,
  `Broken P T` refutes `Hard P U` for every `T < U` (`ASYMPTOTIC.md`).

Assumptions never use oracles. Constructions in an oracle model are submissions to a problem that
allows the oracle ([DSL.md](DSL.md), §7).

## Decision LPN

Import [`SigabaNeoStd.Codes.LPN`](../SigabaNeoStd/Codes/LPN.lean) and open
`SigabaNeo.Codes`. The [parameters](../SigabaNeoStd/Codes/LPN/Parameters.lean)
specify a positive secret dimension `n`, a positive sample count `m` and a real
Bernoulli rate `0 < τ < 1/2`. One uniform secret is used for all rows of a uniform
binary matrix. Each row is followed by its noisy inner product with the secret, or by
an independent uniform bit. The ideal transcript is uniform on `m * (n + 1)` bits.
See [Decision LPN in the Lattice Assumption Zoo](https://latticeassumptionzoo.org/lpn/).

For a fixed natural `C` and a real `δ ∈ (0,1)`, `LPN.inversePower C δ` eventually uses
`n = D`, `m = D^C` and `τ = D^(-δ)`, the parameters of Theorem 1.1 of *Obfuscation from
LPN Alone*. In a Sigaba problem, use `DLPN := LPN` with `p := LPN.inversePower C δ κ`
and, for example, `strength growth(2 ^ (κ ^ (1/3)))`. Equivalently,
`LPN.subexponential ε` accepts a rational exponent in `(0,1)`. This strength uses the
core's slackened bound on **squared** advantage relative to circuit program cost.

No hardness proof is assumed by Std. See the [registration and encoding tests](../SigabaNeoStd/Tests/DecisionLPN.lean).

---

## Three-layer `AssumptionLedger` architecture

To separate immutable cryptographic problem definitions from evolving cryptanalytic knowledge while
keeping `SigabaNeoStd` version-pinned in consumer projects, SigabaNeo separates assumptions into
three layers:

### 1. Frozen definitions and parameter regimes (`SigabaNeoStd`)

`SigabaNeoStd.Lattices.Regimes` defines immutable, strength-free, sample-uncapped parameter
regimes (`LWERegime`, `RingLWERegime`, `ModuleLWERegime`, `CircularRingLWERegime`), `DSL.HasRegime`
instances for their parameter types, and frozen assumption families (`FrozenFamily`: `lweDecision`,
`lweSearch`, `ringLWEDecision`, `ringLWESearch`, `moduleLWEDecision`, `moduleLWESearch`,
`circularRingLWEDecision`).

* **What a `Regime` represents**: A regime maps the security parameter `κ` to the assumption's
  concrete parameters (modulus `q κ`, dimension `n κ` / `2^{logN κ}` / `rank κ`, noise `η κ`,
  sample count `m κ`, secret distribution) together with a certified asymptotic `LatticeProfile` of
  rational `Band`s and a proof `fits` that the parameter sequences inhabit those bands.
* **No baked-in `Hmax`**: `SigabaNeoStd` records no attack-dependent strength limit.
* **No sample cap**: Regimes allow polynomial, superpolynomial or unbounded sample counts via
  `logSamples : Band`, so sample-hungry attacks (Arora–Ge, Coded-BKW) apply automatically in their
  domains.
* **Concise `sigaba problem` syntax with optional regime constraints**: Any single-slot assumption
  whose `Params` type implements `DSL.HasRegime` can be listed directly in `assumptions` without
  writing a local binder `(θ : ...)` or `p := θ.params κ`, in any of three modes:
  1. **Unrestricted (any valid regime allowed)**:
     ```lean
     assumptions
       CircularRingLWE
       RingLWE
     ```
     Submissions choose their regime with `assumes CircularRingLWE (regime := r) with growth(...)`.
  2. **Predicate-restricted (`where`)** — for example, requiring a modulus polynomial in `κ`:
     ```lean
     assumptions
       RingLWE where (·.PolyModulus)
     ```
     Submissions choose `(regime := r)` (discharging `pred r` automatically by `decide`, or via
     `(regime := r, proof := pf)`).
  3. **Fixed single regime (`(regime := r₀)`)**:
     ```lean
     assumptions
       RingLWE (regime := standardRingRegime)
     ```
     Submissions write `assumes RingLWE with growth(...)` directly without repeating `(regime := ...)`.

  Inline `strength growth(...)` and explicit slot bindings remain supported for self-contained
  problems and unit tests.

### 2. Append-only `AssumptionLedger` package (`AssumptionLedger/`)

`AssumptionLedger/` is a standalone Lake package at the repository root (`lake -d AssumptionLedger
build`). Consumer projects **never** import `AssumptionLedger`; only the harness and `sigaba` CLI
read it during eligibility verification.

* **Approved heuristics (`AssumptionLedger.Heuristics`)**: Human-reviewed cryptanalytic heuristics
  (such as BKZ under GSA with classical BDGL16 sieving `2^{0.292 β}`, quantum sieving
  `2^{0.265 β}`, Arora–Ge algebraic linearization, and Blum–Kalai–Wasserman combinatorial collision
  reduction) are declared as named Lean propositions (`HeuristicSpec`) in `approvedHeuristics`.
  Each cost formula explicitly guards its valid parameter and sample domain (non-wrapping noise,
  sample supply, and `encodeSample` input-scanning cost).
* **Verified attack entries (`AttackEntry`)**: Each entry in `AssumptionLedger` proves two
  kernel-checked obligations:
  1. `approved : ApprovedOnly catalog heuristics` — every heuristic dependency belongs to the
     human-approved catalog (`by decide`);
  2. `proof : HeuristicsHold catalog heuristics → ∀ θ t, cost θ = some t → Broken (problem θ) t` —
     a conditional proof of `Broken` from those approved heuristics, or an **unconditional** proof
     when `heuristics = []` (such as the verified 1-tape `ComponentMachine` witness in
     `AssumptionLedger.Attacks.Unconditional`).
* **Append-only invariant**: Entries are only appended, never deleted or edited. By
  `effectiveStrength_prefix_le`, `provedStrength_prefix_le` and `EligibleAt.anti_prefix`
  (`AssumptionLedger.Core`), appending attacks monotonically lowers strengths and shrinks the set
  of eligible premises.

### 3. Dual `min` strengths and canonical value-hash matching

At any regime `θ`, `AssumptionLedger` computes two strengths automatically as the `min` in
`WithTop (Size .bound)` across all applicable entries:

* `provedStrength`: `min` over unconditional proofs (`heuristics = []`) only.
* `effectiveStrength`: `min` over all entries, including conditional proofs under
  `approvedHeuristics` (`effectiveStrength ≤ provedStrength`). Submission eligibility
  (`EligibleAt`, fail-closed on `⊤`) is decided conservatively against `effectiveStrength`.

Problem assumptions are matched against `AssumptionLedger` by **canonical normalized value hash**
(`SigabaNeoStd.AssumptionHash`), normalizing away declaration names, binder names, proof terms and
problem-local `Assumption.H` fields. `AssumptionLedger.Lattices` pins each frozen assumption's
16-hex-character `definitionHash` at compile time.

---

## CLI commands

Build the ledger package once in Core with `lake -d AssumptionLedger build`, then use:

* `sigaba ledger check-submission [--project DIR] --module M --theorem T [-j N] [--json]`: check a
  submission's assumptions and premises against `AssumptionLedger` in Bubblewrap without requiring
  `DIR` to depend on `AssumptionLedger`.
* `sigaba verify [--project DIR] --module M --theorem T [-j N] --ledger [--json]`: run full
  independent kernel replay verification **and** enforce `AssumptionLedger` canonical hash matching
  and `effectiveStrength` premise eligibility in one shot. Passing the resulting JSON file to
  `sigaba circuit report --submission T --verdict verify.json` displays the `AssumptionLedger`
  eligibility status alongside the proof verdict on the generated submission page.

### CI audit

CI requires [independent verification](PAPER.md#read-an-example) with `--ledger` for
both Regev and ExpLUT. The premise tests read the two fresh verdicts. They run even
when no base snapshot is cached. The snapshot comparison below concerns the ledger
itself.

[The CI script](../.github/scripts/audit_ledger.py) runs the built ledger report in
Bubblewrap. It checks the frozen definition hashes, uniqueness of the identifiers,
approved heuristic references and standard axiom policy. CI writes a checksummed
snapshot to the circuit review artifact after the checks pass.

The v1 snapshot format keeps the original serialized names of resource bounds,
their constructor and their projections. The report expands the polynomial
shorthand to the same constructor before hashing. This preserves the identity of
existing entries after the move to `Size .bound`. The encoder still hashes the
arguments, so a changed coefficient changes the cost hash. Only the heuristic
and cost fields use this encoding. The frozen assumption hashes use the ordinary
[canonicalizer](../SigabaNeoStd/AssumptionHash.lean).

Pull requests use the snapshot cached for the exact base commit when available.
The script checks its checksum, preserves each existing assumption ID and definition
hash, and checks that the heuristic list and each assumption's entries only grow
at the end. Existing entries retain their IDs, heuristic dependencies, unconditional
flags and cost hashes. Display names and citations of entries may change. If the
base snapshot is missing, CI records that it skipped the comparison and still
audits the current ledger. Main branch pushes populate the cache for future reviews.

See [ASYMPTOTIC.md](ASYMPTOTIC.md) for the asymptotic order and safe rounding rules.
