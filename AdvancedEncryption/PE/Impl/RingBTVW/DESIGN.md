# Ring BTVW17 §4.2 with dual use and an efficient reduction

This implementation uses the paper's dual-use attribute ciphertexts. The reduction simulates keys
with the gadget trapdoor `W_f` (BTVW17 `KeyGen*`).

## Asymptotic submission

At security index `n`, let `s` be the smallest power of two at least `max 1 ⌈n/128⌉`.
The ring degree is `2^36 · s^4`, the modulus has binary logarithm `2^27 · s^2`, and the uniform
matrix has `2^65 · s^6` columns. The branching-program universe has 128-bit attributes.
`FamilyCorrect.lean` proves correctness and expressiveness at every index.
`Params/FamilyStat.lean` and `FamilyHybrid.lean` bound the statistical losses along this family.

`Params/FamilyRegistry.lean` specifies the two decision Ring-LWE shapes for hybrids 3 and 5
and assigns each the conditional hardness rate `(8, 1, 0)` in the index `n`.
`FamilyReductions.lean` relates both games to attribute hiding, and `FamilyStageCost.lean`
proves polynomial cost for the three compiled reductions, including their key-query handlers.
The public game has target rate `(1, 1, 0)` for cost per squared advantage.
`Submission.lean` records the two premises for that claim. Correctness and expressiveness have
empty premise lists.

## Scheme (over `R_q = ℤ_q[X]/(X^N + 1)`, `q = 2^K`, binary gadget)

* `Setup`: `B = [B₀ | B₁]`, `B₀ ∈ R^{1×m}` uniform, `B₁ = [1 | ā | g − (t ā + e)]` with trapdoor
  `T = [e; t I; I]` (`B₁ T = g`); `B_j ∈ R^{1×W}` uniform for every bit `j` of the attribute
  ciphertexts; `p` uniform.
* `Enc(x, M)`: secret `s`, `c = s B + e₀` (so `c₀' = s B₀ + e₀'` is its `B₀` part),
  `A = [B₀; c₀']`, `Ψᵢ = A Rᵢ + xᵢ G` with binary integer `Rᵢ ∈ {0,1}^{m×W}`, `c_j = s(B_j − ψ_j G̲) + e_j`
  with flooding errors `e_j`, `κ = s p + e' + M ⌊q/2⌋`.
* `KeyGen(f)`: `B_f̂` as before; a key `[B | B_f̂] sk = p` by one try of box rejection
  (`SigabaNeo.Lattices.boxSample`) with the trapdoor of `B₁`.
* `Dec`: as before.

## Hybrids (selective; `x`, `M` fixed)

1. `B_j := B₀ W_j + ψ_j G̲` with binary `W_j` — LHL, seed `B₀` (`isTwoUniversal_binaryHash`), one
   column at a time; the rest of the view is a function of independent coins.
2. Keys with the trapdoor `W_f` of `[B₀ | B₀ W_f + G̲]` (`keyMatrix_sim`) instead of `T` — exact
   (`boxSample_eq`), given a public bound covering both trapdoors.
3. `B₁ := uniform` — Ring-LWE on `(ā, t ā + e)`; the reduction knows every `W`.
4. `c_j := c₀' W_j + e_j''` — noise flooding (`closeTo_shift_vec`).
5. `(c, s p + e')` uniform — Ring-LWE; the reduction computes `Ψ`, `B_j`, `c_j` from `c₀'` and keys
   from `W_f`: efficient.
6. Keys from their ideal law (exact), then `A Rᵢ` and `A W_j` uniform — LHL, seed `A = [B₀; c₀']`
   (two rows) — and `κ` a one-time pad: the view no longer depends on `(x, M)`.

## Done

* `SigabaNeo.Lattices.slp_sim_relation`, `RingBTVW.keyMatrix_sim` (hybrid 2's algebra).
* `SigabaNeo.Lattices.isTwoUniversal_binaryHash`, `closeTo_binaryHash` (hybrids 1, 6; Lib
  `Lattices/LeftoverHash`).
* `RingBTVW.decryptRaw_eq` (correctness, exactly); `RingBTVW.decrypt_correct_of_bounds` over `R_q`
  (the noise reduces to `PE.Impl.RingBTVW`'s with `aᵢ = B₀ Rᵢ`, `eΨᵢ = e₀ Rᵢ`).
* `RingBTVW.hybrid1` (hybrid 1, over any finite ring and coin laws: within
  `|J|·|W|·√(|R|·2^{−|Wd|})/2`).
* `RingBTVW.hybrid4`, `RingBTVW.viewW_real_eq` (hybrid 4: encodings `c₀ W_j + e_j`, under a
  flooding hypothesis; `SigabaNeo.Lattices.closeTo_floodLaw_add` gives it over `R_q`).
* `RingBTVW.real5_eq`, `RingBTVW.unif5_eq` (hybrid 5: the normal-form Ring-LWE reduction gives the
  view of hybrid 4 on a real instance and `h5View` on a uniform one).
* `RingBTVW.hybrid6`, `RingBTVW.finalView_indep` (hybrid 6 from the view `h5View`, and the final
  view does not depend on `(x, M)`).
* `RingBTVW.keyLaw_real_eq_sim` (hybrid 2: real and simulated keys have the same law),
  `RingBTVW.valid_of_mem_support` (keys are valid unless the try aborts).
* `SigabaNeo.Lattices.boxSample_eq` (hybrid 2's exactness).

* `RingBTVW.attributeHiding` (`Security.lean`): **the whole chain**: for any continuation `D` (the
  adversary with a key oracle depending on `mpk` only), the games for `(x₀, M₀)` and `(x₁, M₁)`
  are within `2 (δ₁ + ε + δ₆)` plus the Ring-LWE advantages of the reductions of hybrids 3
  (`reduction3`, secret `t`) and 5 (`reduction5`, normal form) for both challenges.

* `RingBTVW.attributeHiding_rlwe` (`Registry.lean`): the reductions' instance laws are the
  registry's Ring-LWE laws, through explicit word distinguishers.
* Coins: `BitLaws.lean`, `SetupLaw.lean` (every law of the scheme is an image of fair coins), and
  `SigabaNeo.Lattices.BitLaw.uniformOfFinset_map` (the big box).
* **Machines** (`Impl.lean`): `RingBTVW.impl hk c` for the date-window universe, from a
  configuration `Conf` (ring degree, `q = 2^K`, `|Wd|`, error law, flooding width, boxes,
  decomposition, `L`). `Setup`, `Enc`, `KeyGen` realize the scheme's laws exactly
  (`Machine.exists_finiteAlg`), `Dec` computes the decryption, and `Eval`
  (`Gates.DateWindow.winEvalMachine`) authorizes only window predicates, so correctness concerns
  finitely many circuits. `RingBTVW.expressive` for `L ≥ dateBound`.
* **Correctness** (`ImplCorrect.lean`): `RingBTVW.correct`: `PE.Correct` under conditions on the
  parameters (gadget inverse, box coverage by the real trapdoor, short coins, noise bound of every
  window predicate below `q/4`, abort probability of an inner box at most `2^{-κ}`).

* **Shallow `f̂`** (`SigabaNeoStd.Lattices.Homomorphic`): the coefficients of a Ring-GSW NAND are
  summed by a balanced tree of modular additions (`GSWCircuit`), the carry of the adders enters
  gates on the right and NOT is `NAND(1, a)` (`BoolBuild`, `BoolArith`), so a NAND block multiplies
  the noise by `gswFactor WN N k` (`GSWNoise.nb_nandBlock`) and `f̂` of `n` gates stays within
  `gswFactor^n · E` (`nb_fhatSLP`), as BTVW17 requires (the depth of `FHE.Eval` is
  `d · polylog`). The closed form of the noise bound: `RingBTVW.noiseBound_le`.
* **Concrete parameters** (`ConcreteNoise.lean`, `Concrete.lean`): `q = 2^(2^24)`, `k = 2^24 + 1`,
  `N = 2^10`, `|Wd| = 2^35`, centered binomial errors of width 16, flooding below `2^512`,
  `512`-bit key boxes. `RingBTVW.Concrete.correct_concrete`: **`PE.Correct` for the date-window
  universe, with no hypothesis**, and `expressive_concrete`. The window predicates have at most
  375 gates (`Gates.DateWindow.length_winGates`).

## To do

* Machine-level attribute hiding: the math-level chain is done (`attributeHiding_rlwe`); the
  Trusted definition (`HardAt`: `cost / adv² ≥ 2^λ` with explicit cost) needs either reductions
  as machines with explicit step counts or a relaxed definition. Pending the user's decision.
* Tighter parameters: the noise analysis is coarse (a uniform bound over all gates of the
  predicate, crude powers of two); a depth-based bound would shrink `q` by orders of magnitude.

## Relation to mxx's PE (`codes/mxx`, branch `claude/dsl-simplification-arbitrary-compute-e010f1`)

* **Attribute ciphertexts.** mxx's `crates/pe` encrypts `x_t` as `[a_t; −s̄ a_t + e_t] + X^(Bz x_t) G`
  with a fresh uniform `a_t` (`encryption`). `PE/Impl/RingBTVW` follows it; its security proof is
  exact but samples keys from their ideal law. This directory returns to the paper's
  `Ψᵢ = [B₀; c₀] Rᵢ + xᵢ G`, which gives the simulation trapdoor `W_f` and an efficient reduction.
* **Trapdoor.** mxx uses the statistical TrapGen `[ā | g − ā T]` (regularity by the leftover hash
  lemma, `budget`). Here `B₁ = [1 | a | G̲ − (t a + e)]` is pseudorandom under Ring-LWE (hybrid 3),
  and the leftover hash lemma is used for binary integer matrices only (`LeftoverHash`).
* **Predicates and noise.** mxx evaluates branching programs with exponent lookups, not a Ring-GSW
  circuit `f̂`; its date class (`PeClass::date()`) uses `n = 2^15` and `log₂ Q ≈ 355` with a
  worst-case phase error below `Q / 4` (`crates/pe/lean/average-w256-n32768-crt15x24-compact`).
  The noise of `f̂` here grows with the depth of the bit-level Ring-GSW evaluation, so concrete
  parameters for the date windows need a much larger modulus; they are not fixed yet.
* **Gadget algebra.** The NAND step of `Lib/Lattices/Homomorphic` follows mxx's
  `BggMultiplication` (`crates/khe/lean`).
