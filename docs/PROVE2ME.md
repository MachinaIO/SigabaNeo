# Prove2Me survey from November 2026

**Historical context.** This survey describes an earlier external platform and the
statements observed at that time. It is not an installation or verification guide.
Use [independent verification](VERIFICATION.md) for the current local workflow.
No external verdict supplies evidence to the verifier.

## How existing Prove2Me crypto statements model efficiency (survey, November 2026)

These examples came from public theorem pages and were open statements at the time of the survey.

* **Uniform Turing machines.** This is the main approach of the research-paper missions. An
  adversary is a step function `Str → Str` that `PolyTimeComputable` holds of: some Mathlib TM2
  machine computes it in polynomial time. The adversary also has a polynomial bound on its coins.
  Games are Mathlib `PMF`s, negligibility is a plain `ℕ → ℝ` predicate, and hardness is a `Prop`
  given as a hypothesis, for example:

  ```lean
  theorem PPSLattice.lwe_regime_implies_owf (ε : ℝ) (q χ : ℕ → ℕ)
      (hε : 0 < ε) (hε2 : ε < 1 / 2) (hreg : PPSLattice.LWERegime ε q χ)
      (hLWE : PPSLattice.LWEHard q χ) : PPSLattice.OWFExists := by sorry
  ```

  Captains note that this replaces the papers' non-uniform distinguishers with uniform ones. They
  also note that the LWE hypothesis concerns one parameter family, "so it cannot be made vacuous".
* **Non-uniform circuits.** Here efficiency is circuit size (`A.size ≤ t`), and success
  probabilities are finite uniform averages. Some missions state the security notion over all
  adversaries, which makes it information-theoretic. Assumptions are predicates on the primitive
  given as hypotheses (`(hWE : WE.IsWE)`). One mission dropped its LWE headline theorem because
  "the paper never defines LWE or its parameters".
* **Quantum and non-uniform.** Hypotheses are left opaque (`(hLWE : LWEHyp ε)`). One mission
  states what it fixes because the paper leaves it informal: "the LWE parameters, the machine
  model and the honest resource".
* **Purely statistical.** These use a hand-rolled finite PMF over `ℝ` and ℓ¹-distance bounds for
  game hops. Efficiency and negligibility do not appear at all.
* **Randomized algorithms.** One entry uses `IsPolyRandom` and inverse-polynomial advantage
  infinitely often, and replaces exact sampling with a sampler within `2^(-l)` in total variation.

No two missions share a machine model; each mission defines its own. Sigaba Neo differs in that
every algorithm, attacker and reduction is a circuit program with one fixed cost
(`SigabaNeo.Trusted.Program`, [CIRCUIT.md](CIRCUIT.md)), not a notion written for the claim.
