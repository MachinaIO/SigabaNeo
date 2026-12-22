# AdvancedEncryption

The [predicate-encryption primitive](PE.lean) evaluates correctness, expressiveness and weak
attribute hiding along an indexed family of attribute universes. Its
[branching programs](PE/GrowingBranchingProgram.lean) read one fresh byte per layer.
The security parameter n determines the number of layers and the attribute length of 8n bits.
The problem fixes the state count S as an opaque positive constant. A predicate authorizes an attribute
exactly when the program outputs false. The problem fixes `Required` and `Pred` to
the same programs, encoded using the [canonical table words](PE/GrowingBranchingEncoding.lean).
[Padding](PE/GrowingBranchingPadding.lean) preserves the output of every program of positive
width at most S, including programs with zero layers.
For a canonical word, authorization agrees with the encoded program. For a noncanonical
word, KeyGen returns the empty key and evaluation authorizes no attribute. [`Hiding.Fits`](PE/AgreementHiding.lean) states these obligations.

[GrowingBranchingPE](PE/GrowingBranchingProblem.lean) declares the two allowed assumption
families. A submission chooses the parameters and initial strength for each schedule.
Only attribute hiding depends on these premises. Initial validity checks that the registry
covers the requested strengths. The hiding proof assumes the corresponding games are hard
at those strengths. Each `sigaba submission` proves
the full specification and its initial validity. The closed theorems are
`AdvancedEncryption.ExpLUT.LayerFamily.ExpLUT` and
`AdvancedEncryption.RingBTVW.LayerProgram.RingBTVW`.

Each submission proves the tight worst-case executed cost of each algorithm, including its
transition table. Here each submitted machine reads a whole word. A sufficiently long raw
input spends the full clock in the loader, so these particular worst-case costs equal the
clock plus table size. This statement includes malformed inputs. It does not imply that a
well-formed input takes that long. The separate repeated-call workload `PE.cost` below uses clocks.
ExpLUT claims Setup n²⁵ and Enc, KeyGen, Dec n²⁶, all proved (`LayerFamily.cost_tight`).
RingBTVW claims Setup n³⁴, Enc n⁴⁰, KeyGen n⁴¹ and Dec n⁴⁸, all proved (`cost_tight`).
Both entries belong to the same primitive and registry. [`Growing.ranked_eq`](PE/Standings.lean)
proves that both are eligible initially and ExpLUT ranks first by maximum cost (n²⁶ versus n⁴⁸).

## Implementations

* **ExpLUT.** For b = ⌈log₂(256S)⌉ and u = (b+16)(n+1), the modulus is the Mersenne number
  with bit width 1024u². The ring degree is 2 raised to b+1+2⌊log₂(n+1)⌋.
  The compiled Setup machine realizes the indexed public and secret key law.
  Its encoded public key has Θ(n¹¹) bits for fixed S. The Setup clock is at least n²⁵, and
  its clock plus description length is Θ(n²⁵).
  [Setup cost certificate](PE/ExpLUT.lean) ·
  [Setup theorem](PE/ExpLUT/Family/LayerSetup.lean) · [Public key length](PE/ExpLUT/Family/LayerKeySize.lean)
  At each positive layer count the compiled encryption machine reads the public key, the
  8n-bit attribute and the message from the primitive's framed input. Its output distribution
  equals the scheme's encoded ciphertext law, including all sampled errors.
  The clock of the complete encryption machine is the sum of the four arithmetic phases and
  Θ(n²²) steps for loading, sampling, normalization, initialization, cleanup, framing and output.
  A single encryption costs Θ(n²⁶). The final attribute loop gives the matching clock lower
  bound. `PE.cost` charges n clocks and one description, giving a contribution of Θ(n²⁷)
  and a lower bound of n²⁷ on the total at each positive index. The transition table has
  Θ(n¹¹) states and degree 11 under the harness comparison.
  [Encryption certificates](PE/ExpLUT.lean) · [Transition table](PE/ExpLUT/Family/LayerEncStates.lean) ·
  [Public encryption law](PE/ExpLUT/Family/LayerEnc.lean) ·
  [Clock decomposition](PE/ExpLUT/Family/LayerOutputCost.lean) ·
  [Arithmetic upper bound](PE/ExpLUT/Family/LayerArithmeticCost.lean) ·
  [Matching lower bound](PE/ExpLUT/Family/LayerArithmeticLower.lean)
  The public evaluator accepts a serialized program exactly when its tables output false
  on the supplied attribute. Every required program has such an encoding.
  For every positive layer count, the finite-clock KeyGen machine reads the framed master secret
  and canonical predicate, computes the public key matrix and samples the encoded secret key.
  Its output distribution includes the abort outcome of the one-try box sampler.
  [Predicate encoding and expressiveness](PE/ExpLUT/Family/LayerPredicate.lean) ·
  [Matrix evaluator theorem](PE/ExpLUT/Family/LayerKeyPublic.lean) ·
  [KeyGen machine and distribution](PE/ExpLUT/Family/LayerKeyGen.lean)
  After parsing the harness input, installing the register-machine templates and moving
  the predicate cost O(n¹⁵). Splitting the master key into its public key and trapdoor costs
  O(n²²). KeyGen then initializes the matrix evaluator and reads four public-key fields.
  The combined clock of those four reads, charged at their actual entry tape lengths,
  has tight degree 22. The final read skips an offset of at least n¹¹ to reach the
  automorphism matrices. Its unary scan alone costs at least n²².
  Installing the evaluator constants costs O(n²¹). The entire prefix from the input parser
  through scratch initialization has tight degree 22. Each of the 105 tapes then has
  length O(n¹¹), and the transition counter contains exactly n−1 bits. In every update,
  the inner table loop has exactly 2^address(S) rounds, independent of n for fixed S.
  The full public-matrix evaluation over all n layers costs O(n²⁶) per KeyGen call
  and leaves all tape lengths O(n¹¹). At tape capacity M and row parameter K,
  each table iteration costs O((2K+1)(M+1)⁷). The matrix-product loop
  reads its 2K columns from the installed template, including inside the automorphism chain. The coefficient routines and ring additions
  return exactly one N·K-bit word in the compiler bounds. Each matrix entry therefore
  adds at most N·K bits to the accumulator, including in nested table loops.
  Outside the evaluator, the prefix through proposal sampling costs O(n²²).
  Decoding the sampled candidate costs O(n²¹) per call, including template installation,
  both counted loops and the final copy. It leaves all tapes at length O(n¹¹).
  [Candidate decoding and cumulative clock](PE/ExpLUT/Family/LayerKeyDecoderClock.lean) ·
  [KeyGen prefix through proposal sampling](PE/ExpLUT/Family/LayerKeyCandidateEntry.lean) ·
  [Full evaluator clock](PE/ExpLUT/Family/LayerKeyTableArithmetic.lean) ·
  [Matrix assembly](PE/ExpLUT/Family/LayerKeyMatrixClock.lean).
  [VM initialization](PE/ExpLUT/Family/LayerKeyEntryClock.lean) ·
  [Master-key and field reads](PE/ExpLUT/Family/LayerKeyFieldClock.lean) ·
  [Submitted KeyGen field clock](PE/ExpLUT/Family/LayerKeyTemplateSpace.lean) ·
  [Evaluator entry clock and counter](PE/ExpLUT/Family/LayerKeyPrefixClock.lean).
  The proposal samples Θ(n⁸) fair bits. Building its unary counter takes at least n¹⁶
  steps. Reading the framed input takes Θ(n²²) clock steps. The length and predicate
  validators add Θ(n¹¹) control states to the KeyGen body. In the correction phase,
  at least n⁶ indexed reads each use a unary offset of at least n¹⁰. Scanning each such
  offset costs at least n²⁰ clock steps. This gives a lower bound of n²⁶ per KeyGen call
  and n²⁷ for the n calls in `PE.cost`.
  The first fetch from each array can use the full O(n¹¹) tape capacity. For subsequent
  fetches, the clock depends only on tapes bounded by O(n¹⁰). For a coordinate with K reads,
  the resulting cost is O((n¹¹)² + K·(n¹⁰)²). Since K = O(n²), all O(n⁴) coordinates
  together cost O(n²⁶). [Indexed read bounds](PE/ExpLUT/Family/LayerGatherBudget.lean) ·
  [Full correction pass](PE/ExpLUT/Family/LayerCorrectionPass.lean).
  The correction output tape holds at most one ring word per processed coordinate.
  Its length is O(n⁸) at every prefix of the submitted enumeration, including the full pass.
  At these same prefixes the digit array uses O(n⁶) bits, the candidate array uses O(n⁸),
  and the trapdoor matrix retained from the master key uses O(n¹⁰).
  The positive and negative coefficient builders, the public-row loop and the nested digit
  loops leave all 105 tapes at length O(n¹¹) on entry to correction. Consequently the full
  correction pass takes O(n²⁶) steps per KeyGen call. Key assembly then gathers O(n⁴) coordinates
  with an O(n²⁶) clock and O(n¹¹) exit space. Charged across n calls, correction and assembly
  together contribute O(n²⁷). The acceptance test uses Θ(n²) states and has clock O(n²⁶)
  per call, including radius initialization, all coordinate tests and the zero key on rejection.
  Public-row computation takes O(n²⁶) steps and the remaining target and digit computation
  takes O(n²²). The complete validated KeyGen clock is Θ(n²⁶) per call.
  The clock decomposition includes packing and framing the result and uses the loader's
  actual parser capacity of L+1 for a maximum encoded input length L.
  [Complete KeyGen clock bound](PE/ExpLUT/Family/LayerPublicRowClock.lean) ·
  [Digit clock](PE/ExpLUT/Family/LayerKeyDigitClock.lean) ·
  [Complete KeyGen clock decomposition](PE/ExpLUT/Family/LayerKeyTotalClock.lean) ·
  [Acceptance clock](PE/ExpLUT/Family/LayerKeyBoxClock.lean) ·
  [Key assembly and combined clock](PE/ExpLUT/Family/LayerKeyAssemblyClock.lean) ·
  [Public-row and digit workspace](PE/ExpLUT/Family/LayerKeyDigitWork.lean) ·
  [Complete correction clock](PE/ExpLUT/Family/LayerCorrectionPass.lean) ·
  [Digit and candidate arrays](PE/ExpLUT/Family/LayerKeyDigitsSpace.lean) ·
  [Correction entry in KeyGen](PE/ExpLUT/Family/LayerCorrectionEntry.lean) ·
  [Acceptance state count](PE/ExpLUT/Family/LayerKeyAcceptSize.lean) ·
  [Active tape proof](PE/ExpLUT/Family/LayerKeyReadTapes.lean) ·
  [Trapdoor read upper bound](PE/ExpLUT/Family/LayerKeyFetchClock.lean) ·
  [KeyGen correction clock](PE/ExpLUT/Family/LayerKeyCorrectionLower.lean) · [Input parser cost](PE/ExpLUT/Family/LayerKeyParserCost.lean) ·
  [Proposal cost](PE/ExpLUT/Family/LayerKeyCoinCost.lean)
  At every positive layer count, the deterministic decryption machine reads the harness
  input (parameter word, encoded key, predicate and ciphertext). It visits every layer,
  computes the public and encrypted rows, and returns the framed bit obtained by mathematical
  decryption. Parsing the four harness inputs, installing the templates and splitting the
  key and ciphertext fields take Θ(n²²) clock steps together. At entry to the first layer
  every tape has length bound O(n¹¹), and the gadget matrix tape has length bound at least n¹¹.
  All 352 tape-length bounds remain O(n¹¹) at every layer boundary and after final decoding.
  In particular, a segment read with index i ≤ n−1 takes O(n²³) steps when started at its
  layer boundary. Each table coefficient costs O(n¹⁹), including the loader. With the state
  count fixed, the number of table coefficients per layer is constant. Every layer costs
  O(n²⁵), including its matrix multiplication and address computations. Summed across the
  n layers, the matrix multiplications alone give a matching Ω(n²⁶) clock lower bound.
  One complete Dec clock costs Θ(n²⁶). The n calls and one description cost Θ(n²⁷).
  [Coefficient clock](PE/ExpLUT/Family/LayerValueClock.lean) ·
  [Complete decryption charge](PE/ExpLUT/Family/LayerAddressSweep.lean).
  The full decryption transition table has tight degree 11, including all n layers.
  [Traversal and coefficient space bounds](PE/ExpLUT/Family/LayerCoefficientSpace.lean) ·
  [Decryption table cost](PE/ExpLUT/Family/LayerDecSize.lean) ·
  [Decryption prefix clock and tape lengths](PE/ExpLUT/Family/LayerDecFrontCost.lean) ·
  [Clocked decryption and output theorem](PE/ExpLUT/Family/LayerDecryptionMachine.lean) ·
  [Traversal](PE/ExpLUT/Family/LayerCipherTraversal.lean) ·
  [Serialized input and initialization](PE/ExpLUT/Family/LayerCipherWords.lean)
  KeyGen validates the full predicate table before sampling. For every secret key,
  an overlong query or a predicate outside the canonical table encoding returns the empty key.
  Relative to the sampler loaded at the same capacity, validation adds at most O(n²²)
  clock steps per call and O(n²³) over all n calls.
  [Checked KeyGen](PE/ExpLUT/Family/LayerKeyGen.lean) · [Oracle laws](PE/ExpLUT/Family/LayerOperations.lean).
  For every supported Setup output and every predicate word, the KeyGen distribution
  depends only on the public key. The adaptive harness game therefore has the same output
  distribution with the public-key-only challenger, for any challenge kernel.
  [KeyGen and game equivalence](PE/ExpLUT/Family/LayerIdealKey.lean).
  The growing-layer simulator has a finite-coin machine and a proved ciphertext law.
  The statistical loss fits the target budget after accounting for all attributes.
  `LayerFamily.ExpLUT_spec` proves correctness, expressiveness, attribute hiding
  under the registered circular Ring-LWE premise, and the tight cost of each algorithm.
  [Full submission](PE/ExpLUT.lean) · [Reduction overhead](PE/ExpLUT/Family/LayerReductionFactor.lean).
  [Simulator](PE/ExpLUT/Family/LayerSimulation.lean) · [Security bound](PE/ExpLUT/Family/LayerSecurity.lean).
  The box and trapdoor margins cover all T ≤ n layers. For each authorized attribute at n > 0, the
  assembled implementation recovers either message bit with probability at least 1 − 2⁻ⁿ
  in the harness experiment. The theorem `Operations.correct` proves `PE.Correct` at every
  index for every predicate word the evaluator authorizes.
  [Harness correctness](PE/ExpLUT/Family/LayerCorrectness.lean) ·
  [Implementation](PE/ExpLUT/Family/LayerImplementation.lean).
  For n fresh positions the two public-hash losses and the trapdoor-hash loss are each at
  most 2^(−184u), where u = (b+16)(n+1). The implemented flood sampler has statistical
  loss at most 2^(−10n−8) for all sufficiently large n at fixed b. Together these terms,
  including both trapdoor hybrids, cost at most 2^(−n−1) after summing over all 8n-bit attributes.
  [Hybrid bounds](PE/ExpLUT/Family/LayerHashLoss.lean) ·
  [Parameters and margins](PE/ExpLUT/Family/LayerParameters.lean) ·
  [Decryption theorem](PE/ExpLUT/Family/LayerCorrect.lean) ·
  [Recovery probability](PE/ExpLUT/Family/LayerRecovery.lean)
* **RingBTVW.** The compiler shares each state's continuation across all its predecessors.
  Its straight-line program contains exactly 1+1020Sn NAND gates for n > 0. The register
  evaluator uses two more NANDs to write the selected output last. The register stream and
  public predicate word compute the same branching program. On initialized tapes the compiled
  register program executes the public-key NAND and writes the homomorphic output bundle. The unary register block has
  Θ(n²) bits for fixed S. The compiled Setup machine samples and encodes the public and master secret keys at each index.
  Its table of random public rows has Θ(n¹⁷) bits. Building the counter for that many samples yields a clock lower bound of n³⁴.
  The compiled Setup machine, including its transition table, costs Θ(n³⁴).
  [Setup machine and law](PE/RingBTVW/LayerSetup.lean) · [Tight Setup cost](PE/RingBTVW/LayerSetupCost.lean)
  For every layer count, the compiled encryption machine maps the encoded public key, attribute
  and message to the scheme's ciphertext distribution. Its clock and description together
  have tight degree 40. `PE.cost` charges the clock n times and the description once, so
  encryption contributes Θ(n⁴¹) to the total. Any implementation using this encryptor costs at least n⁴¹.
  [Encryption distribution](PE/RingBTVW/LayerEncryptionLaw.lean) ·
  [Encryption cost certificates](PE/RingBTVW/LayerEncryptionCost.lean)
  [The table decoder](PE/RingBTVW/TableFront.lean) translates each canonical word to a gate
  encoding. KeyGen, decryption, public evaluation and the corresponding simulation handlers
  use that same translation. The resulting circuit computes the original program.
  [Predicate decoder](PE/RingBTVW/LayerDecode.lean)
  The public evaluator realizes every required program at all indices,
  including the empty input. For positive n the row evaluator reads a framed master key and
  the compiler's internal register stream, constructs a Θ(n¹⁷)-bit store and returns the
  encoded homomorphic output rows. The store length is independent of the sampled key.
  The compiled matrix stage passes those rows to the key-matrix sum and returns the encoded scheme key matrix.
  The finite-clock key machine preserves the master key while it evaluates this matrix, then samples
  and frames the secret key. It reads the same public predicate word as the authorization evaluator. For every
  compiled program at positive n, its output distribution agrees with the scheme, including rejected
  proposals. The sampler draws Θ(n¹²) bits and the public-row loader requires at least n³⁴ clock steps.
  On entry tapes of length O(n¹⁷), the entire rejection sampler takes O(n³⁶) steps,
  including template installation and splitting the serialized master key. The per-tape
  certificate bounds the sweep count by O(n¹⁹). The sampler leaves output tapes of length
  O(n¹⁷). With the same input-length bound, the entire public matrix stage, including the
  register interpreter and row projection, takes at most n^(41+ε) steps eventually for every
  ε > 0 and leaves tapes of length O(n¹⁷).
  [KeyGen matrix clock and output space](PE/RingBTVW/LayerPublicMatrixCost.lean) ·
  [The KeyGen guard](PE/RingBTVW/TableKeyGuard.lean) checks the request length and the
  table word on the sampler's tapes. It clears its workspace before invoking the sampler.
  Rejected requests emit nothing, even on a timeout. The guard takes O(n³⁴) steps, so the
  combined machine retains upper clock degree 41 and O(n¹⁷) states.
  Conversely, the register interpreter calls the public NAND, which takes at least n²⁶ steps
  on its installed templates, inside register loops of total degree 15, so the guarded KeyGen
  clock is at least n⁴¹. KeyGen therefore costs Θ(n⁴¹) (`key_cost_tight`).
  [KeyGen clock](PE/RingBTVW/LayerKeyClock.lean) · [KeyGen table](PE/RingBTVW/LayerKeySize.lean) ·
  [KeyGen clock lower bound](PE/RingBTVW/LayerKeyClockLower.lean) ·
  [Proposal clock](PE/RingBTVW/LayerKeyProposal.lean) ·
  [Public word conversion](PE/RingBTVW/LayerKeyFront.lean) · [Key cost bounds](PE/RingBTVW/LayerKeyCost.lean) ·
  [Key machine and distribution](PE/RingBTVW/LayerKeyMachine.lean) ·
  [Key-matrix machine and law](PE/RingBTVW/LayerGateSum.lean) ·
  [Row evaluator machine](PE/RingBTVW/LayerGateMachine.lean) · [Store length proof](PE/RingBTVW/LayerGateStore.lean)
  Each public NAND has a certified O(n²⁶)
  clock when its operand and scratch tapes satisfy the input bounds.
  [Public NAND clock](PE/RingBTVW/LayerGateCost.lean)
  For the compiled growing predicate, the Ring-GSW register machine evaluates the public ciphertext matrices.
  The BGG register machine evaluates the encrypted rows and passes its output tape directly to the matrix
  summation program. A single tape program runs both circuits, extracts the second GSW row,
  adds the rows, and feeds the result to the three decryption dot products. Both register banks are built from the serialized public key, ciphertext and predicate
  register stream. The BGG loader reads the ciphertext coefficient bits in circuit index order.
  For a predicate compiled from a positive number of layers, the clocked Dec machine reads
  the harness input tuple, converts its public predicate into registers and returns the framed
  bit computed by the scheme. Setup, KeyGen, Enc, Dec and Eval form one PE implementation.
  Dec receives an input of length O(n¹⁷). Its parser and both ciphertext loaders together
  have tight clock degree 34 on the assembled 796-tape machine. At the entry to circuit
  evaluation, all tapes have length O(n¹⁷), and each register interpreter's counter has
  exactly 3 + 1020Sn entries. The theorem `machine_clock` gives the full Dec clock as
  the sum of the input transfer (twice the input bound plus two), this initialization,
  the circuit evaluation and decoding clock on the initialized tapes, and eight steps
  for transferring the three-bit framed answer.
  [Loader clock and counter lengths](PE/RingBTVW/LayerCipherLoaderCost.lean) ·
  [Parser clock](PE/RingBTVW/LayerDecryptionCost.lean) ·
  [Template lengths](PE/RingBTVW/LayerCipherTemplateCost.lean) ·
  [GSW input](PE/RingBTVW/LayerCipherInput.lean) · [BGG input](PE/RingBTVW/LayerCipherRows.lean) ·
  [Register machines](PE/RingBTVW/LayerCipherRegisters.lean) ·
  [Compiled row program](PE/RingBTVW/LayerCipherMachine.lean) · [Clocked Dec](PE/RingBTVW/LayerDecryption.lean) · [PE implementation](PE/RingBTVW/LayerImplementation.lean)
  Each initialized BGG and GSW arithmetic step on its 132 local tapes has an O(n²⁶) clock.
  Embedded in a larger bank, the same step has an O(n³³) clock when the local inputs fit,
  ambient lengths are O(n¹⁷), and tape 89 has at least (n+1)¹⁰ bits. Both loaders install
  a reference word of that length or greater, and both arithmetic steps preserve it.
  On all 132 gate tapes the loader output satisfies the corresponding arithmetic
  input bound. Each embedded arithmetic step returns its local tapes within that bound.
  The balanced addition tree has exactly 65 + 6 roundLog(m) rounds at parameter index m.
  For fixed S this is O(log(n+1)) as the layer count grows.
  [Initialization and tree depth](PE/RingBTVW/LayerGateInitialization.lean) ·
  [Ciphertext gate clocks](PE/RingBTVW/LayerCipherGateCost.lean)
  The BGG matrix projection inside Dec has tight clock Θ(n⁴¹). Tape zero retains
  at least n¹⁷ bits in the clock calculation while the projection runs its nested scans.
  The projection leaves every tape within O(n¹⁷) bits.
  [Projection bounds](PE/RingBTVW/LayerFieldCost.lean) · [Tight projection clock](PE/RingBTVW/LayerFieldLower.lean)
  After both register interpreters and row addition, every tape is still O(n¹⁷) bits
  long. On that physical store, the complete remaining decryption program `decFinB`
  takes O(n³⁵) steps. The six operand reads and the radius cost O(n³⁴), as does
  template installation. The three dot products, two additions and subtraction cost
  O(n³⁵), including O(n¹⁸) sweeps. The rounding and output block costs O(n³⁴).
  The theorem `decryption_final_clock` applies these bounds to the submitted Dec machine.
  [Circuit output space](PE/RingBTVW/LayerCircuitSpace.lean) ·
  [Final decryption clock](PE/RingBTVW/LayerRoundCost.lean)
  In the assembled Dec machine the complete GSW register interpreter takes O(n³⁶) steps.
  Each round, including register access, the arithmetic step and write-back, takes O(n³⁵)
  steps on the shared tapes, and the compiler supplies 3 + 1020Sn rounds.
  The exact identity `RegisterCost.decryption_clock` separates the BGG interpreter from
  the rest of Dec. That remainder, including GSW, has tight degree 41.
  [GSW clock and tight remainder](PE/RingBTVW/LayerRegisterClock.lean)
  On the loaded physical bank, a BGG arithmetic step has tight clock degree 33.
  Following the first round of each nested loop in the compiled register interpreter
  proves a lower bound of n⁴⁸ per decryption. For the matching upper degree, a
  bound on each of the 120 word registers is checked against the loader and every
  copy in the interpreter. The tree-height register grows logarithmically. With
  these bounds the clock is eventually at most n^(48+ε) for every ε > 0.
  `decryption_clock_tight` gives tight degree 48 for the complete Dec clock.
  The compiled machine has O(n¹⁷) states. Counting n clocks and one transition table,
  `decryption_charged_tight` proves tight degree 49 for the Dec contribution.
  [Compiled state count](PE/RingBTVW/LayerDecryptionSize.lean) ·
  [Arithmetic step bounds](PE/RingBTVW/LayerGateLower.lean) ·
  [BGG interpreter lower bound](PE/RingBTVW/LayerBggClockLower.lean) ·
  [BGG interpreter upper bound](PE/RingBTVW/LayerBggClockUpper.lean)
  The lattice parameters use the index
  128(3+1020Sn), which covers the register depth. At positive depth, public evaluation,
  KeyGen and Dec read the same bounded predicate word and select the destination of the
  final register instruction. On each compiler output this reconstructs the original circuit
  and output wire. For every authorized predicate and attribute, the four clocked honest
  machines recover either message bit with probability at least 1 − 2⁻ⁿ. The theorem
  `LayerProgram.correct` establishes `PE.Correct` at every index.
  For the growing attribute space of cardinality 2^(8n), the five statistical terms
  from the two leftover-hash bounds and error flooding sum to at most 2^(-(n+1))
  after accounting for the choice of attribute. The simulator samples the product-uniform
  ciphertext law for every encoded public key. At every positive depth, the submitted
  key oracle answers each bounded query with the public ideal key law and rejects every
  oversized query. For each bounded unauthorized query, the binary matrices known to the
  hybrid determine a simulated trapdoor. One box-sampling attempt with that trapdoor gives
  exactly the public response distribution, including on noncanonical query words. Replacing its answers by these laws preserves the observation of every
  adaptive game, including the authorization flag. For every admissible adversary, the
  square root of the submitted decision gain is bounded by the statistical loss plus the
  distinguishing gaps of three explicit tests on encoded Ring-LWE instances. The real
  and ideal third-hybrid tests use the same registered parameters. For each test, the compiled
  input decoder recovers both sample rows on the support of both registry laws. Its clock
  and description together cost O(n³⁴). Composing the decoder with a row-test machine
  multiplies its cost by at most a common O(n³⁴) factor. `hiding_of_row_tests` reduces
  the attribute-hiding proof to constructing three machines on these parsed rows
  with the required acceptance probabilities and polynomial reduction overhead.
  The growing-layer postprocessor reads an 8n-bit attribute and a one-bit message.
  `hiding_of_row_challengers` composes each challenger with any submitted distinguisher.
  It suffices to produce the guarded observation from the decoded rows at cost at most
  B(n) times the oracle adversary cost, for one polynomial bound B.
  The tagged row pair initializes the state directly. The state containing the attribute,
  message flag, public key and base ciphertext occupies O(n¹⁷) bits. The selected state also stores the attribute and the private matrices used by the key sampler.
  Its full serialized width is O(n²³). On this layout, public-key projection costs O(n⁴⁰),
  the seven-tape challenge costs O(n⁴⁶), and postprocessing costs O(n⁴⁶) times the adversary cost.
  The public-key projection takes O(n³⁴) steps. The eight-tape postprocessor costs at
  most O(n³⁴) times the oracle adversary cost, including its description.
  The seven-tape challenge component drops the public-key field and, for message one,
  flips the high bit of the constant coefficient of κ. Its clock is O(n³⁴), its control
  size is O(n), and its output tape bound is O(n¹⁷) with every scratch tape cleared.
  The authorization flag is determined for every query word by its length and the
  output bit of the decoded register program. On flagged runs the postprocessor
  returns one rejection word, so matching the key laws on unflagged queries suffices
  for equality of the complete postprocessed distributions.
  For each decoded row pair, the selection kernels retain those matrices and project
  to the corresponding hybrid view. The ideal third hybrid draws the delivered ciphertext
  independently of the GSW rows used for key simulation. Given the public key and the
  query-specific simulated matrix, the initialized 90-tape sampler produces exactly
  the selected oracle’s response distribution for every query within the length bound.
  The 544-tape query program reads the serialized selected state and the query word,
  decodes the predicate, and initializes both register banks for each row. It writes the
  entire simulated matrix on tape two. The 634-tape key handler passes this matrix and the
  public key to the randomized sampler. `selectedKey_law` proves its exact response law
  on every query, including malformed and overlong words, and that it clears all scratch
  tapes. A separate four-tape program checks authorization for arbitrary query words with
  clock O(n⁴) and program size O(n²). Given an implementation of row selection and
  tape-length certificates, `selected_handles` connects these programs, the public-key
  projection and the challenge to all three oracle operations. The same routines work for
  every input row pair. For the ideal third hybrid, `selects_ideal_of_three` reuses any
  sampler for the real third hybrid, copies the encoded public key and witness, and appends
  a new ciphertext drawn from fair bits. For input capacity O(n²³), the refresh alone has
  clock O(n⁴⁶) and program size O(n²³). For hybrid five, the compiled sampler appends the
  scalar, binary columns, binary matrices and flooding errors to the tagged input rows.
  The next machine reads those fields and computes the first ciphertext row. Its output
  tapes jointly contain the sampled scalar and the corresponding affine row. Starting from
  the tagged input, `drawGsw_law` proves the joint output distribution of the complete
  Ring-GSW rows Ψ and the ciphertext rows cⱼ = c₀Wⱼ + eⱼ. Both are computed from
  the same sampled fields, for all 8n attribute bits. The machine then extracts the coefficient
  bits of Ψ and computes every public row Bⱼ. `sampled_rows_law` identifies the joint
  distribution of (Bⱼ, Ψ, cⱼ) and the complete encoded key witness with their joint law in
  the specified hybrid-five experiment. The witness includes the row-major forms of both
  sampled matrix families. The complete fifth selector also computes the trapdoor row
  and scalar ciphertext component. `Five.selection_law` proves that its packed output
  has the joint law of the specified public key, ciphertext and witness, with all scratch
  tapes empty. For the real third hybrid, `selectThree_normalRows` proves that drawing
  a normal-form row pair and applying the fifth selector reproduces the joint view and
  witness, even conditional on a particular input pair. The third selector samples seven fields, evaluates the affine
  transformation on the encoded rows and passes the result to the fifth selector. The
  ideal third selector then refreshes the delivered ciphertext. `rowSelector_law` proves
  the exact output law in all three cases. On polynomial-size input tapes, the compiled
  random-field samplers for hybrids five and three have polynomial clock and workspace
  bounds. Their program sizes are O(n) and O(n²), respectively.
  [Sampler time and workspace](PE/RingBTVW/LayerSamplingCost.lean).
  `rowComponents` assembles the selectors with
  the public-key, key-query, authorization and challenge programs. `rowBounds` certifies the component output tapes for every size.
  `rowMachine_law` proves that inlining the three query handlers and postprocessing the
  final state produces the guarded observation on every input pair. For hybrid j its
  cost is at most `rowFactor S t hS j × A.cost`, where n = t+1. The factor is an explicit
  function of the handlers, parser-output capacity and postprocessor. A polynomial bound
  on their sum suffices for the conditional hiding proof by `hiding_of_row_factor`.
  `rowFactor_poly` accounts for embedding the parameter word, compiling the three handlers
  and running the postprocessor. All three selectors have polynomial size, clock and output
  width on their handler inputs. The selected-key handler computes each trapdoor matrix
  row with polynomial clock and additive workspace growth. Unrolling all rows keeps both
  the total clock and generated code size polynomial. The final copy pays for the output width.
  `RingBTVW_spec` combines the hiding proof with correctness, expressiveness and the
  per-algorithm execution cost proofs.
  `RingBTVW_valid` establishes eligibility at the initial registry strengths.
  [Selected-key resource proof](PE/RingBTVW/LayerRowKeyResources.lean) ·
  [Checked submission](PE/RingBTVW.lean) ·
  [Compiled challenger and cost inequality](PE/RingBTVW/LayerRowMachine.lean) ·
  [Component output bounds](PE/RingBTVW/LayerRowBounds.lean) ·
  [Compiled selectors and components](PE/RingBTVW/LayerRowThreeProgram.lean) ·
  [Third-to-fifth selection identity](PE/RingBTVW/LayerRowThreeSelection.lean) ·
  [Normal-form coin sampler](PE/RingBTVW/LayerRowThreeCoins.lean) ·
  [Complete fifth selector](PE/RingBTVW/LayerRowFiveSelection.lean) ·
  [Hybrid-five sampler](PE/RingBTVW/LayerRowFiveCoins.lean) ·
  [Public and ciphertext row distribution](PE/RingBTVW/LayerRowFivePublic.lean) ·
  [Hybrid-five joint ciphertext rows](PE/RingBTVW/LayerRowFiveGsw.lean) ·
  [Hybrid-five affine row](PE/RingBTVW/LayerRowFiveArithmetic.lean) ·
  [Ideal selection and ciphertext refresh](PE/RingBTVW/LayerRowIdealSetup.lean) ·
  [Authorization law and resources](PE/RingBTVW/LayerRowAuthorization.lean) ·
  [Compiled handler interface](PE/RingBTVW/LayerRowComponents.lean) ·
  [Key handler and response law](PE/RingBTVW/LayerRowAnswer.lean) ·
  [Query-to-matrix program](PE/RingBTVW/LayerRowMatrix.lean) ·
  [Register initialization from the selected state](PE/RingBTVW/LayerRowBanks.lean) ·
  [Trapdoor matrix computation](PE/RingBTVW/LayerRowTrapdoor.lean) ·
  [Witness row extraction](PE/RingBTVW/LayerRowStreams.lean) ·
  [Selected-state layout](PE/RingBTVW/LayerRowLayout.lean) ·
  [Initialized key sampler](PE/RingBTVW/LayerRowKeySampler.lean) ·
  [Selection kernels and projection laws](PE/RingBTVW/LayerRowSelection.lean) ·
  [Simulated key oracle and guarded distribution](PE/RingBTVW/LayerRowKeys.lean) ·
  [Challenge component](PE/RingBTVW/LayerRowChallenge.lean) ·
  [Row state and public-key component](PE/RingBTVW/LayerRowState.lean) ·
  [Reduction input decoder](PE/RingBTVW/LayerReductionDecoder.lean) ·
  [Hybrid views](PE/RingBTVW/LayerHybridViews.lean) · [Encoded tests and gain inequality](PE/RingBTVW/LayerHybridChain.lean) ·
  [Simulated key answers](PE/RingBTVW/LayerSimulatedKeys.lean) · [Key oracle laws](PE/RingBTVW/LayerIdealKey.lean) · [Game equivalence](PE/RingBTVW/LayerGameBridge.lean) ·
  [Simulator law](PE/RingBTVW/LayerSimulation.lean) ·
  [Statistical hybrid losses](PE/RingBTVW/LayerHybridLoss.lean) ·
  [Harness correctness and tight total cost](PE/RingBTVW.lean) ·
  [Register agreement](PE/RingBTVW/LayerRegisterAgreement.lean) ·
  [Expressiveness](PE/RingBTVW/LayerPublicEval.lean) · [Homomorphic evaluator](PE/RingBTVW/LayerEvaluator.lean) ·
  [Parameters and decryption theorem](PE/RingBTVW/LayerNoise.lean) ·
  [Compiler](PE/RingBTVW/LayerProgram.lean) · [Register stream](PE/RingBTVW/LayerRegisters.lean) ·
  [Recovery probability](PE/RingBTVW/LayerRecovery.lean)

## Cost certification

The submissions claim the cost of each algorithm separately (see above). The totals below are
those of the experiments' accounting (`PE.cost`), which charges the Setup clock once, the KeyGen, Enc and Dec clocks n times each,
and each of the four machine descriptions once. For RingBTVW,
`LayerProgram.implementation_cost_tight` proves tight degree 49 for this sum at every fixed
positive state count S. The lower bound is n⁴⁹ and the eventual upper bound is n^(49+ε) for
every ε > 0. For ExpLUT, `LayerFamily.implementation_cost_bounds` proves n²⁷ ≤ total ≤ C·n²⁷ for
every positive n, where C depends only on the fixed state count. The theorem
`LayerFamily.implementation_cost_tight` certifies the resulting degree 27 for `PE.cost`.
The single KeyGen description costs O(n¹⁹). Subtracting the repeated KeyGen clock
leaves Θ(n²⁷), including all four descriptions. KeyGen contributes at least n²⁷ by
itself, so its repeated clock determines the degree of the total.
Across the n layers of one ExpLUT Dec call, the indexed ciphertext reads take Θ(n²³)
clock steps, including the copies of the selected segments. Layer i skips i segments, each with Θ(n¹⁰) template cells. Each cell scanned
while the input matrix is retained costs Θ(n¹¹) steps. [Segment clock bounds](PE/ExpLUT/Family/LayerSegmentLower.lean).

For every positive n, the complete matrix multiplication blocks in one Dec call take
between n²⁶ and C·n²⁶ clock steps, with C depending only on the fixed state count.
Each layer costs Θ(n²⁵), uniformly over its index. The upper bound includes indexed
reads, deinterleaving and all accumulator calls at their actual input tape widths.
The lower bound counts the nested ring and matrix loops while the input matrix is retained.
Across the n Dec calls these blocks alone cost Θ(n²⁷).
[Clock bounds for all layers](PE/ExpLUT/Family/LayerMultiplyTight.lean).
The first ring multiplication in that accumulator costs Θ(n¹⁹) in every layer. The bound
includes both operand loads, the Mersenne multiplication and the result store on the
352-tape machine. [Per-layer multiplication proof](PE/ExpLUT/Family/LayerRingMultiplyClock.lean).

In each Dec call, the parser, final conjugate sums, threshold decoding and output
together cost O(n²³). Subtracting the work of the address computations and their
accumulator transfers from Dec leaves Θ(n²⁶). [Decryption clock split](PE/ExpLUT/Family/LayerAddressTotal.lean).

Within those two clocks, removing KeyGen matrix evaluation leaves O(n²⁶) per KeyGen call,
and removing the layer traversal leaves O(n²³) per Dec call. After charging n calls of each,
`cost_outside_evaluators_upper` bounds the remaining terms of `PE.cost` together by O(n²⁷).
[KeyGen state count](PE/ExpLUT/Family/LayerKeyProgramSize.lean) · [Total cost](PE/ExpLUT.lean).
For any proposed rate, `tight_iff_repeated_key_clock` proves that a tight certificate for
the repeated KeyGen clock is equivalent to a tight certificate for `PE.cost`. In the security proof,
`implementation_game_chain` connects both submitted games to a single circular Ring-LWE
experiment. The finite-bit sampler pays one approximation error on each instance law.
`trapdoor_game_acceptance` proves that retaining the sampled programming and answering
adaptive key queries with its simulated trapdoor gives the same guarded acceptance probability.
This includes malformed predicate words, aborts, and all positive layer counts.
On each encoded circular instance the reduction starts with a decoder of cost O(n²²).
Its 40-tape setup program samples the encoded state of the adaptive game from the
decoded instance and the selected 8n-bit attribute. The encoded state occupies O(n¹¹)
bits. At the framed handler input, the compiled setup routine has clock O(n²²)
and O(n¹¹) control states. Its output bound assigns zero bits to every scratch
tape, including after lifting it to the full handler's tape layout.
[Registry decoder and state width](PE/ExpLUT/Family/LayerReductionDecoder.lean) ·
[Setup sampling law](PE/ExpLUT/Family/LayerReductionSetup.lean) ·
[Handler clock and state bounds](PE/ExpLUT/Family/LayerReductionSetupCost.lean).
For public-key reconstruction, `publicPrefix_run` and `publicSuffix_run` serialize B, H,
and d directly from the sampled state. For any row and programming column,
`hashBlock_run` computes the canonical binary hash used in the four intervening
public-key fields. Its clock stays polynomial at polynomial input widths, its control state
count is O(n¹⁵), and its 247 scratch tapes are cleared between calls.
`initialMatrix_run` proves that adding the gadget entries and serializing the resulting
words appends exactly the full A₀ field to the supplied prefix. The remaining entry
programs read the selected layer byte, reconstruct both input ciphertext rows and apply
the helper automorphisms. `publicKey_law` proves that their combined tape program
returns the entire encoded public key prescribed by the reduction on every sampled
state and leaves every scratch tape empty. For either challenge bit,
`challengeProgram_law` proves that the tape program returns the specified ciphertext
distribution, including the automorphism hashes, flooding errors and message shift.
[Public-key field layout](PE/ExpLUT/Family/LayerReductionFields.lean) ·
[Binary hash program](PE/ExpLUT/Family/LayerReductionHash.lean) ·
[Initial public matrix](PE/ExpLUT/Family/LayerReductionMatrix.lean) ·
[Complete public-key program](PE/ExpLUT/Family/LayerReductionPublic.lean) ·
[Challenge ciphertext program](PE/ExpLUT/Family/LayerReductionChallenge.lean).
`hiding_of_instance_tests` proves indexed attribute hiding given a costed machine
realizing the adaptive circular Ring-LWE test. For every encoded valid predicate,
`ReductionSetup.evaluatedKey_law` verifies the 105-tape key program starting with the
encoded public key, query and simulated rows. It evaluates the query, draws its own
fair coins and decodes the candidate. Prefixing its key output with the supplied public
key gives the exact response distribution, including rejection. The 107-tape program in `ReductionSetup.packetKey_law` computes those rows from
the slab packets, restores the public key and query, and gives the same exact response law.
For every positive state count and layer count, the 363-tape preparation reads the
sampled state and the current query, reconstructs the public key, and writes each
private and public matrix row in the order the evaluator consumes it. The 470-tape
program prefixes the public key to the result on a single output tape.
The 472-tape key handler first checks the transition table and returns the empty
word for malformed queries. Its output distribution is exactly the key oracle of
the circular-instance game for every query word. The authorization program checks the same
table, follows its transitions on the selected attribute and tests the last output bit.
Setup, public key, key queries, authorization and challenge ciphertext are assembled in
`ReductionSetup.components`, with a proof of the output law for each. The registry test decodes
its input, runs all adaptive queries, and passes the guarded observation to the final
distinguisher. For each circular instance its acceptance probability equals the game’s.
At index n = t + 1 the test costs at most `testFactor S t hS * A.cost * D.cost`.
`handler_states` proves a polynomial bound on the number of states of all three compiled
handlers. This includes public-key reconstruction, the adaptive key evaluator, both
challenge branches and the malformed-query path. `key_clock` bounds the simulated key
handler on the reduction’s input widths. Together with the setup, public-key, authorization
and challenge clocks, this gives the polynomial overhead used by `ExpLUT_spec`. For the authorization routine,
the transition-table size is
O(n) and the clock on the handler input is O(n²). For the key handler,
`readyKey_size` bounds the transition-table size of the 107-tape evaluator by O(n¹⁸).
`PacketStream.count_degree` bounds the number of packet parts by O(n¹¹). These are
resource bounds on the reduction used in the security proof. `KeyMaterial.resources`
bounds both the clock and tape widths of the public-key and packet reconstruction used
by the key handler. `ValidKey.staging_clock` bounds the compiled staging program after
register installation. `ValidKey.matrix_resources` proves that the complete compiled
`simKeyC` evaluator takes polynomial time and produces polynomial tape widths on those
installed inputs. The proof counts every slab and every layer. An evaluated row has
width at most L² + L³ when its four template operands have width at most L. Each slab
therefore appends a polynomial number of bits independently of the accumulated queue
length. The evaluator then splits and transposes both slab families. The next stage restores the public key and
reconstructs the simulated matrix X. `ValidKey.row_resources` bounds its compiled
clock and output widths for every public, helper and unit row. The proof uses the
fixed address width for the doubling loop and counts all entries of the growing rows.
The evaluated-key sampler re-evaluates the predicate, draws independent proposal coins,
decodes the candidate and applies the simulated correction. Its clock and output widths are
polynomial even through the rejection branch. The handler proof also charges format validation,
restoring saved fields, prefixing the response and clearing scratch tapes.
[Sampler resources](PE/ExpLUT/Family/LayerReductionProgramClock.lean) ·
[Proposal and rejection](PE/ExpLUT/Family/LayerReductionProposalClock.lean).
[Row reconstruction](PE/ExpLUT/Family/LayerReductionRowMatrixClock.lean) ·
[Slab iteration proof](PE/ExpLUT/Family/LayerReductionSlabLoop.lean) ·
[Transposition proof](PE/ExpLUT/Family/LayerReductionTransposeClock.lean) ·
[Staging and slab reads](PE/ExpLUT/Family/LayerReductionStagingClock.lean) ·
[Key evaluator size](PE/ExpLUT/Family/LayerReductionKeySize.lean) ·
[Packet stream](PE/ExpLUT/Family/LayerReductionPacketStream.lean).
[Packet preparation](PE/ExpLUT/Family/LayerReductionKeyMaterial.lean) ·
[Valid-key output](PE/ExpLUT/Family/LayerReductionValidKey.lean) ·
[Adaptive key handler](PE/ExpLUT/Family/LayerReductionKeyOracle.lean) ·
[Five oracle components](PE/ExpLUT/Family/LayerReductionComponents.lean) ·
[Registry test and cost](PE/ExpLUT/Family/LayerReductionTestCost.lean).
[Hybrid games](PE/ExpLUT/Family/LayerGameBridge.lean) · [Circular instance test](PE/ExpLUT/Family/LayerSecurity.lean).

The project requires the core at `..` and shares its packages (`packagesDir = "../.lake/packages"`),
so build the core first:

```bash
lake build                          # at the repository root
cd AdvancedEncryption && lake build
```
