# What a verification result means

SigabaNeo checks one named theorem in one recorded environment. A caller supplies the
project and, optionally, an independently reviewed problem. Source control, editing,
research, review and publication are choices for the caller. No service or database
participates in the proof check.

## The statement

For a problem `X` and a submission `U`, the [trusted definition](../SigabaNeo/Trusted/Submission.lean)
is equivalent to the following conjunction. Here `X` includes any choices for open slots.

```lean
Spec X (Registry.of X.assumptions) U.data ∧
  U.data.Valid (Registry.initial X.assumptions)
```

`Spec` requires the generic rules of the implementation circuit (`Implementation.Valid`),
agreement of each submitted NAND network with its source program for every
index, input and reply, determinism of the algorithms whose signatures take
no randomness, and every property
under its own declared premises and for every allowed oracle implementation satisfying
the oracle properties. The DSL also requires and emits a second theorem,
`U.nandCosts`, proving the [NAND formulas](CIRCUIT.md) against those same networks.
Ranking consumes this evidence separately from `Submission.Goal`.
Initial validity checks the requested strengths against the initial registry. It does not prove those premises. A conditional lemma can support
this theorem, but the submission itself must be closed.

[Standings](../SigabaNeo/Standings.lean) takes entries and a strength schedule explicitly.
The [ranking functions](../SigabaNeoStd/Circuit/Asymptotic.lean) take cost
certificates and an algorithm priority order. A strict improvement requires
fewer installed NANDs for every sufficiently large index in the first
differing algorithm. An inconclusive comparison gives no ranking. The
schedule can change eligibility without changing the proof of `Spec`.
Verification covers the named submission goal.

## Inputs and trust

The reviewer selects the verifier, a provisioned Core installation, its exact Lean/Lake
toolchain and dependencies, and the host isolation facilities. Protect them, the scratch
parent and the approval reference from changes by the submitter. Use a separate
installation from any checkout the submitter controls. Do not run a candidate's own
copy of the verifier. Provision packages once from trusted sources. The reviewer is
responsible for the correspondence of installed build products to those sources.
`doctor` checks availability, toolchain version, package revisions and source cleanliness
of the pinned dependencies. It loads the checker, submission vocabulary and DSL as the
runtime user inside isolation. This probes their imports without attesting the build
or checking every optional library module.

Treat the project's Lake configuration, Lean sources, local path packages, caches and
build products as untrusted. A project path grant lets the build see that package's
staged sources. A grant never turns a package into a trusted library. The optional
documentation plugin has no role in this process.

| Input | Binding |
| --- | --- |
| Toolchain | Exact project and installed version from `lean-toolchain` |
| Core | Selected checkout by resolved path or exact Git pin, plus actual Lean and configuration bytes in `coreDigest` |
| Verifier | CLI, Python verification code and resolver bytes in `verifierDigest`, Lean checker included in `coreDigest` |
| Packages | Installed revisions compared with Core's lock and consumer pins, plus local package source hashes in `dependencyDigest` |
| Project | Staged source and config, including uncommitted files, in `sourceDigest`. Resolved module, source, package, import and option records in `resolvedModulesDigest` |
| Approval | Reviewed external snapshot content in `approvalDigest` |

These SHA-256 identifiers distinguish inputs. File names and relevant bytes both matter.
The project digest is conservative and can change for unused Lean sources. Reports, notes,
Git history and consumer build caches supply no proof evidence. Run against a stable
source tree. The verifier snapshots files once and checks the staged bytes. It cannot
make concurrent edits across many files atomic.

## Independent check

1. [The CLI](../bin/sigaba) loads the verifier from its installation with isolated
   Python imports. [The runtime](../python/sigaba_runtime.py) resolves the installed
   toolchain without invoking a download shim. Git inspects only the selected
   installation and its provisioned packages. The consumer can have no Git metadata.
2. [Staging](../python/sigaba_project.py) copies Lean sources, standard Lake configuration,
   toolchain and manifest into a fresh directory. It checks the consumer's lock and
   allowed local roots. [The resolver](../python/Resolve.lean) runs inside Bubblewrap,
   loads the package and dependency configurations with explicit location overrides,
   uses Lake's module ownership rules and parses import headers with Lean. Its plan is
   untrusted. The parent checks packages, dependency declarations, paths, names, options,
   shadowing, reachability and the selected module. An unsupported layout fails closed.
3. Compile imports before importers with the pinned Lean executable. Each invocation has
   a single read-only source, read-only provisioned libraries and frozen earlier imports.
   It can write temporary files and its own disposable outputs. Only bounded regular
   module artifacts cross to the fresh library. No consumer build script, command line,
   report or output directory is carried into the checker.
4. [The checker](../SigabaNeo/Trusted/Check.lean) starts in a separate sandbox with a
   verifier-authored driver and read-only request. Import the selected module with
   extension loading disabled. Check the actual local module set against the plan.
   Inspect declaration owners and expressions in the imported environment.
5. Require `U`, `U.target` and `U.data` in the requested module. The theorem must have
   exactly the closed type `U.target`. Its data must use the submission constructor.
   Extract the primitive and its registry from the type of the data. Check the problem,
   assumptions and registry definitions and their owner. Reconstruct the application
   of the trusted `Submission.Goal` to the same primitive, assumptions and `U.data`.
   Compare the exact target expression. Merely providing an alias, a proposition that
   reduces to a true one, or a theorem imported from elsewhere is insufficient.
6. Replay the loaded project and local dependency modules, imported DSL and Std modules,
   and `SigabaNeo.Standings` when imported. The base contains the provisioned Lean and
   upstream libraries, trusted Core modules and the Core umbrella when needed. Refuse
   any overlap between the imported base and the replay set. Check local declarations
   for unsafe and partial code, foreign implementations and replacement implementations.
   The checker recognizes the compiler's recursive and constructor-index auxiliaries.
   Axiom collection runs on the reconstructed kernel environment. Only `propext`,
   `Classical.choice` and `Quot.sound` may occur in the theorem's dependencies.
   This includes indirect uses through the proposition, data, helpers and proofs.
7. [Result handling](../python/sigaba_verify.py) requires a successful checker process
   and a new, bounded, regular JSON file in its private output directory. A fresh
   request identifier covers the scope, selected names, input digests and environment.
   Validate that identifier, the returned names, replay coverage, verdict and axiom
   list. Compiler output and previously saved results cannot establish success.
   The public result omits the request identifier so repeated checks can be compared.

## Specifying a particular problem

A proof for its own goal can answer a different question from the one a reviewer intended.
In `submission` scope the checker makes no approval claim. A reviewer can run
`sigaba statement snapshot` on a clean author checkout to check the declaration and freeze
its entire local import closure. Protect this JSON and independently record its digest.
A valid checksum can be recomputed by anyone with write access. The snapshot is an input
to a human approval decision, never a signature.

In `approved_problem` scope the verifier requires the reviewed module records, exact
sources, effective options, pinned imports and environment. It compiles the
specification from the snapshot before making any solution module available. It checks
the problem's actual name, owner and loaded import closure and then the full submission.
Keep proofs and implementation details outside the reviewed modules. Deliberate holes
remain choices for the submission. Fix any choice the author wants to constrain in the
specification. Moving or editing an approved module requires a new review.

## Vacuity

A true proposition can be a poor model. Check that the domains are inhabited where
required, that premises can hold together and that bad implementations actually fail.
The [example problem](../tests/integration/ExampleProject/ExampleProject/Fixed.lean)
deliberately uses two trivial requirements to teach the interface.

The separate [generic test adapter](../SigabaNeo/Trusted/Claim.lean) checks authored
claims with an explicit list of hypotheses. Its definitions cannot import arbitrary
solution modules. An implication with a false hypothesis can be provable even when the
conclusion is false. The adapter records which hypotheses are used and refuses a
`submissionTheorem` field. It is private to the generic fixtures. The public verifier
never accepts a hypothesis as an extra Lean axiom.

## Limits

The check relies on Lean's kernel, loader and artifact decoding (`importModules` /
`CompactedRegion.read`), the installed software and the host isolation boundary.
Because `.olean` files compiled by the pinned Lean executable inside the build sandbox
are deserialized before kernel replay, adversarial or corrupted binary artifacts
targeting Lean's `.olean` deserializer are outside the supported threat model.
The check does not establish the safety of executing candidate programs on the host,
the intent of a specification, the truth of model assumptions or the absence of gaps
in unused declarations. Executable configuration can depend on its environment. The
verdict concerns the recorded resolution and modules produced in the supported isolated
environment. It cannot certify arbitrary build hooks or reproduce another machine's build.

Use external CPU, memory, process, disk and time limits appropriate to the workload.
An isolation failure, missing tool, timeout, interruption or invalid evidence gives no
verified result. See [supported layouts and operational limits](VERIFICATION.md#supported-inputs-and-limits).
