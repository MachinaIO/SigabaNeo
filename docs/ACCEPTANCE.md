# Independent verification acceptance record

Local checks on Linux with `leanprover/lean4:v4.36.0-rc2`. The starting worktree was clean
at `c32094d436c6f1732a038742c345eed6bc314eac`. The five changes are on the same branch.
Of 27 acceptance criteria, 26 passed and V09 was partially exercised. The unrun
cases are listed below. No public revision or release was created.

## Change sequence

| Change | Files and evidence |
| --- | --- |
| 1 · `18bc3622` | Added the standalone [ExampleProject](../tests/integration/ExampleProject), its offline setup helper and `test_consumer`. The old CLI expected a repository diff and had no external project selector. The old statement route staged a generic claim, used Core's manifest and excluded local solution imports from definitions. |
| 2 · `906af598` | Added the [checker](../SigabaNeo/Trusted/Check.lean), private [generic adapter](../SigabaNeo/Trusted/Claim.lean), [Lake resolver](../python/Resolve.lean), project, runtime, verification and CLI modules, statement integration, and binding, replay, approval and evidence tests. The replacement passed the external and closed-submission regressions before removal. |
| 3 · `9916c2c5` | Added [bin/sigaba](../bin/sigaba), [release hashing](../python/sigaba_release.py) and [container smoke tests](../tests/container_smoke.py). Changed the Lake roots, both workflows, test discovery and contributor instructions. Removed the node repository implementation, assembler, platform modules, schemas, templates, controller, dashboard, automatic merge code, worker profile and obsolete tests. |
| 4 · `aa4376e3` | Replaced nine skill entries, the launcher and private pin with one [portable skill](../plugin/skills/sigaba/SKILL.md). Updated both marketplaces, three host manifests, packaging tests and CI. |
| 5 · this change | Added the [migration](MIGRATION.md), [synthetic example](../tests/integration/Migration.lean), pin checks and release validation. Replaced onboarding and trust documentation and removed stale service instructions. Checked the actual Docker build context, the ordinary Lake lock and an independent installation. |

At the baseline, `lake build` completed 20,018 jobs. Both Lean regressions, all five
`test_submission` methods and the selected 19 generic checker methods passed. The
generic positive cases were `echo`, `vacuous` and `vacuous-hyp`. The private generic adapter
checks a claim against its declared list of hypotheses, which can be empty. A closed
submission has its own checker. It requires an exact owner, constructed data, typed
registry and target. The underlying `Spec`, `Submission.Goal`, initial validity, DSL,
costs and standings are unchanged.
See [Design](DESIGN.md) for the proof policy and trusted base.

## Reproduction

Use the [standalone setup](VERIFICATION.md) or the [quick start](../README.md#try-a-standalone-project).
The clean build used a source export without a Git checkout, existing Core build,
project cache or installed plugin requirement. Only the 11 locked dependency checkouts
and their provisioned build products were copied. All 11 revisions were checked.
`lake build` completed 20,010 jobs. The two Lean regressions passed, followed by
35 of 35 selected test units in 296 seconds on the final run. The additional positive
fixture run passed in 42 seconds. Together these runs cover 85 Python test methods.

```sh
lake build
lake env lean tests/Standings.lean
lake env lean tests/Submission.lean
./tests/run.sh -j 5 --inner 1 --memory 54 \
  test_benchmark test_check.Dev test_check.Negative test_consumer test_project \
  test_cli test_distribution test_submission test_release test_statement test_evidence test_migration
docker build -f docker/Dockerfile -t sigaba-local .
python3 -B tests/container_smoke.py sigaba-local --against "$work/problem.json"
```

The container command uses the example reference from the quick start. Run the
command from Core. Omitting `--against` runs the two unanchored controls only.

The additional generic positive run selected three fixtures in the existing test
method. The other 18 generic tests ran without filtering their assertions.

```sh
PYTHONPATH=python/tests:python SIGABA_TEST_JOBS=1 python3 -B - <<'PY'
import unittest
import test_check as suite
suite.cases = lambda: [suite.load(name) for name in ("echo", "vacuous", "vacuous-hyp")]
unittest.main(suite, argv=["test_check", "Cases"], verbosity=2)
PY
```

The unfiltered `./tests/run.sh` and the full generic discovery run were **not run**.
The domain-specific cryptanalysis suites and the `evlwe` generic fixture remain outside
these results. Default discovery retains those tests. No hosted CI or publication job
was triggered.

The two [CI jobs](../.github/workflows/ci.yml) were exercised locally. The interface
command passed 16 tests. A second source export with an empty Core build and provisioned
upstream dependencies built just `SigabaNeo SigabaNeoDSL SigabaNeoStd.Encode.Enum`
(6,481 jobs). Its only compiled Std module was `Encode.Enum`. The standings check,
`doctor` and the 26 project tests passed there. These methods overlap the suite above.
The expanded proof import check passed on both installations.
After extending `doctor`, the interface checks and the nine affected environment and
project checks were rerun, including the new missing-import control.

In a separate check, Lake itself generated both a path lock and a Git lock for the
example. Each used `lake --no-cache --keep-toolchain update` with the 11 transitive
packages provisioned locally. For the Git case a process-local URL mapping pointed to
a disposable repository containing the verifier sources. No public commit was needed.
After setting aside the entire consumer `.lake` directory, both projects verified
against the same problem snapshot. Their approval, resolved module and dependency
digests, axioms and replay results agreed. Their source digests differed as expected
because the Lake configuration and lock changed.

## Test matrix

Names below refer to [python/tests](../python/tests). `External`, `Approved`, `Binding` and
`Setup` are classes in [test_project.py](../python/tests/test_project.py). `Packaging` and
`Presence` are in [test_distribution.py](../python/tests/test_distribution.py).

| ID | Status | Test and observation |
| --- | --- | --- |
| P01 | Passed | `Consumer.test_p01_clean_build` builds outside Core and inspects the proof term for both local helper constants. |
| P02 | Passed | `External.test_p02_p05_i01_o02_fresh_home` verifies `ExampleProject.result` and replays `ExampleProject.Lemmas`. |
| P03 | Passed | `Approved.test_v01_v05_p03_ordinary_edits` renames a lemma, splits a module, updates imports, deletes a file and rebuilds. The source digest changes. The expanded test checks replay of the added proof, DSL, Std and standings modules. |
| P04 | Passed | `External.test_p04_custom_lean_config_nested` and `test_p04_toml_options_and_directory` exercise both configurations, options, custom roots and a nested working directory. `Setup.test_p04_ambiguous_and_missing_modules` rejects ambiguity. |
| P05 | Passed | `External.test_p02_p05_i01_o02_fresh_home` uses an independent non-Git package, fresh home and network-isolated subprocesses. Also checked a lock generated by `lake update` with the consumer's entire `.lake` absent. |
| P06 | Passed | `External.test_p06_same_names_different_implementations` distinguishes two projects with identical declaration names. |
| V01 | Passed | `Approved.test_v01_v05_p03_ordinary_edits` matches the separate reference after removal of the author's project. |
| V02 | Passed | `Approved.test_v02_transitive_change` and `test_v02_different_problem_same_imports` verify the new self-goals and reject them in approval scope. |
| V03 | Passed | `Binding.test_v03_theorem_binding` rejects unrelated, alias, open, wrong-data and wrong-owner proofs in the binding phase. |
| V04 | Passed | `Binding.test_v04_forbidden_transitive_and_unfinished`, `test_v04_external_local_package` and `test_v04_kernel_replay` reject named axioms, `sorryAx` and a malformed declaration after ordinary compilation. `test_compiler_generated_code` covers generated and imitated auxiliaries. |
| V05 | Passed | `Approved.test_v01_v05_p03_ordinary_edits` retains the approval identity through proof edits. |
| V06 | Passed | `Setup.test_v06_environment_errors`, `test_v06_undeclared_or_shadowed_core`, `Approved.test_v06_bad_snapshot` and `Presence.test_v06_installed_pins` check missing or mismatched inputs, a clean local Git pin and modified dependency sources. Removing the installed transitive import `Primitive.olean` gives exit 2 from both diagnostics and verification. |
| V07 | Passed | `External.test_v07_stale_build_and_report` and `test_v07_frozen_import_and_forged_output` leave previous files untouched and reject the modified source. `test_evidence.Evidence` checks malformed, unsafe and mismatched results. |
| V08 | Passed | `Setup.test_v08_interruption_and_timeout`, `test_v08_no_isolation` and `test_v08_unsafe_source` return errors and leave no verifier scratch state. |
| V09 | Partial | `test_submission.Submission`, `test_check.Dev`, `test_check.Negative` and the three selected `Cases.test_cases` fixtures passed. The remaining generic fixture is unrun. |
| I01 | Passed | `External.test_p02_p05_i01_o02_fresh_home` and `Presence.test_s04_same_verifier` run help, diagnostics and checks from outside Core without an installed client or credentials. |
| I02 | Passed | The local CI commands and [container_smoke.py](../tests/container_smoke.py) passed. The container verified the example in both scopes and rejected a type-correct imitation with exit 1 in `binding`. |
| I03 | Passed | `Migration.test_i03_duplicate_solutions_and_conditional` compiles the old proofs separately, coexists after renaming, rejects `pending` and verifies `complete` against the original problem. |
| I04 | Passed | `Hashes.test_i04_metadata` and `test_transitive_std_manifest` check deterministic output and propagation of changes. `StdBuild.test_every_std_module_is_built` covers all 492 Std modules. |
| O01 | Passed | `CommandLine.test_o01_removed_commands` checks both CLI filenames, retired dispatch and old claim-client invocations. Each fails with exit 2 and preserves a sentinel. |
| O02 | Passed | `External.test_p02_p05_i01_o02_fresh_home` uses failing executable doubles for provider and GitHub clients on success and rejection. None runs. |
| O03 | Passed | `CommandLine.test_o03_runtime_boundary` checks imports, removals and image entry point. `Presence.test_s04_same_verifier` omits the plugin. `container_smoke.check_context` checks all 530 files seen by Docker. |
| S01 | Passed | `Packaging.test_s01_one_entry_point` checks the complete package inventory, executable bits, duplicate locations and links. |
| S02 | Passed | `Packaging.test_s02_portable_copy` resolves all relative references in a standalone copy and checks the restricted front matter. The local skill validator parsed the YAML. |
| S03 | Passed | `Packaging.test_s03_discovery_paths_and_versions` covers the three manifests and two marketplace entries. Live discovery is recorded below. |
| S04 | Passed | `Presence.test_s04_lean_examples` compiles the documentation examples. `test_s04_same_verifier` checks identical complete JSON and exit 0 at both scopes before and after adding the plugin. |
| S05 | Passed | `Packaging.test_s05_guidance_and_prompts` and manual review cover the five topics and neutral prompts. The DSL snippets match the compiled fixture files. |

## Container diagnostics

The initial container build completed, but some dependency caches had unpacked as
root-owned files with mode 0600. Lean reported `failed to open file` for
`Batteries/Tactic/Lint/Basic.olean` with `Permission denied`. The first verifier
misclassified this as a rejected submission. With the updated verifier and the same
unreadable inputs, both `doctor` and `verify` returned exit 2 with `phase = dependencies`.
The image now sets read access while copying the provisioned dependencies and checks
the library files as UID 1000. See [container isolation](VERIFICATION.md#container)
for the process-local settings required by nested Bubblewrap.

The final Linux amd64 image built 20,010 jobs offline using the provisioned dependency
stage. Two attempts to fetch the same inputs again encountered a DNS failure during
Mathlib checkout. The successful build reused the original pinned download stage.
Docker reported the local image ID
`sha256:3212b979f46be3db77086674a38aea56cc5c67e09254f43ab5f2c55d0a363e47`.
It ran `/core/bin/sigaba` as `1000:1000` with no network, a read-only project and the
reviewer's reference mounted read-only. Both successful checks replayed 15 modules.
The approved host and container outputs agreed except for `coreRevision` (Git checkout
versus source export) and `sourceDigest` (different Core paths in the consumer lock).
The negative diagnostic was `expected a closed submission ExampleProject.result for
ExampleProject.result.data`.

## Local discovery

The static tests above use Python with no client dependency. Separate smoke checks
used copies of the local distribution with disposable client homes. All six Markdown
files installed by each client matched the canonical bytes. No model was invoked.

| Client | Actual local check | Result |
| --- | --- | --- |
| Claude Code 2.1.354 | Validated package and marketplace, installed from local marketplace, inspected `plugin details` | One skill, zero agents, hooks, MCP or LSP servers. Optional listing icon warning. |
| Codex CLI 0.179.0 | Installed from local marketplace, checked `plugin list` and the local `skills/list` protocol | One enabled `sigaba-neo:sigaba`. A second home containing only the copied folder discovered `sigaba` without a plugin ID. |
| Antigravity 1.6.1 | Strict plugin validation, local install and `plugin list --json` | One enabled skill `sigaba`. No agents, hooks, servers or sidecars. Generic icon note. |

The package deliberately contains only guidance and distribution metadata. No copy
of Core, launcher, provider adapter, scheduling policy or automatic startup is included.

## Evidence and release boundary

The local example verified in both scopes with 15 replayed modules. Its standalone
problem snapshot checked 13 modules. The closed standard-library example
`SigabaNeo.Examples.RegevPKE.Regev` replayed 198. The observed Lean axiom list was
`propext`, `Classical.choice` and `Quot.sound`. The following identifiers cover the
tested inputs. Absolute paths in the example lock can change the project digest.

| Input | SHA-256 |
| --- | --- |
| Core sources and pins | `625e0099862790e487da493dae4041d1c1dccee04bc510c7b8931602c76e1c4d` |
| CLI and resolver | `81c94aa9200ef374b5998346be59db5d1beef6281fa0cb8a504e7c27f0791b4a` |
| Reviewed example snapshot | `995bbe45c51e6b07548e29e56f1c60a129f7dd063aea401576defbff768ab62d` |
| Untagged release metadata, identically generated twice | `7e4bb420a73ebedc8f7833169666c69350f44404b469db0c698eaaff24c2ab53` |

The two specified tracked-file searches found 9 and 11 matching lines respectively.
All matches were in the [migration table](MIGRATION.md), explicit CLI retirement
diagnostics and regression assertions. Older mathematical provenance comments and
the dated [platform survey](PROVE2ME.md) are historical.
The generic fixtures remain separate from public submission verification.

The CLI and plugin use 0.9.0 locally. The existing Lake package version is still
0.1.0. Select the library by path until a compatible full commit is published.
A release maintainer can later publish the selected revision and
image, record its digest and confirm the public Git pin. No external research checkout,
user installation, remote setting, branch protection or published artifact was changed.
