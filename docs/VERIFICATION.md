# Independent verification

Use a trusted checkout of Core. The project being checked can be an ordinary directory, including one
with uncommitted edits. Keep the checker, toolchain, approved problem and temporary directory outside
it. Run ordinary Lake commands only in projects you trust. A Lake configuration and a Lean source
file can both execute code.

## Install the library and CLI

Use Linux with Python 3.10 or later, Git, Elan, and Bubblewrap with unprivileged user namespaces.
The host must allow `bwrap --unshare-all`. Install the exact toolchain in `lean-toolchain`. In the
checkout selected by the reviewer, run the following once. Provisioning may need network access.

```sh
CORE=$(pwd -P)
elan toolchain install "$(cat lean-toolchain)"
lake build
export PATH="$CORE/bin:$PATH"
sigaba version
sigaba doctor --json
```

These instructions apply to CLI 0.9.0. The Lake package version alone cannot identify
the verifier. Check the selected Core path, revision and digests in `doctor`. Run it as
the user who will verify submissions. It loads the checker, submission vocabulary and
DSL in isolation, including their transitive imports.

Keep this checkout and its `.lake/packages` and build products together. The verifier checks
the Git revisions and rejects source or configuration edits in those pinned packages. Provision
the installation independently of the candidate. To use a fresh home, set
`ELAN_HOME` to the provisioned Elan directory. The checker never installs tools, downloads a missing
package or updates a lock. Missing isolation is a setup error. There is no unsandboxed fallback.

For an existing project, copy the Core toolchain pin and add the following to `lakefile.toml`,
substituting the actual absolute path. In `lakefile.lean` the equivalent is
`require SigabaNeo from "/path/to/core"`. The library and the executable are installed separately.

```toml
[[require]]
name = "SigabaNeo"
path = "/path/to/core"
```

Alternatively, use `git = "https://github.com/MachinaIO/SigabaNeo.git"` and set `rev` to the full
40-character commit of a published compatible checkout in place of `path`. The CLI checkout must
have that commit and clean library sources. Use a path for unpublished changes. Resolve packages
once with `lake update`, review `lake-manifest.json`, and build with `lake build`. Commit the lock
if you want to reproduce the package selection. A project's cache is never a verifier input.

## Try both scopes

The example uses the DSL's teaching primitive with two trivial requirements, one proved by a
lemma from another module. The result makes no claim that the implementation circuit implements an
echo service. Run these commands after the setup above.

```sh
work=$(mktemp -d)
python3 "$CORE/tests/prepare_example.py" "$work/ExampleProject"
cd "$work/ExampleProject"
lake build
sigaba verify --module ExampleProject.EchoIdentity --theorem ExampleProject.EchoIdentity --json
```

The helper creates a new independent Lake project using the already provisioned package pins.
It is just an offline fixture setup. A normal consumer needs only the Lake package. The default
project is the closest enclosing Lake package. From elsewhere, pass `--project "$work/ExampleProject"`.
Use the module that **declares** the theorem. An umbrella import cannot claim its ownership.

**Self-check.** `scope = submission` and `approvedProblemMatched = null` establish the named closed
theorem for the problem it declares. A different, easier problem can also give this verdict.

**Problem review.** Start from the author's clean, independently obtained sources. Read the
primitive, fixed parameters, allowed holes, requirements, oracle configuration, assumptions,
initial strengths and all imported definitions. Keep solution modules outside that import closure.
In this demonstration the untouched example supplies the author's sources.

```sh
sigaba statement snapshot --project "$work/ExampleProject" \
  --module ExampleProject.Fixed --problem ExampleProject.Fixed \
  --out "$work/problem.json" --json
```

The result `checked_problem` means the declaration was checked and a new file was created. The file
contains the selected module, problem, transitive local source text, relevant Lake options, imports,
package identities and digests for the toolchain and pinned inputs. Inspect it. Author approval is
a separate decision. Record the returned `approvalDigest` in a place controlled by the reviewer.
The checksum identifies the reference. Anyone who can replace the reference can recompute it.

**Approved check.** Supply the reviewed file from a location outside the candidate tree, read-only
to the submitter. The original author's checkout is no longer needed. After editing the solution,
run the following command and compare its `approvalDigest` with the recorded value.

```sh
sigaba verify --project "$work/ExampleProject" \
  --module ExampleProject.EchoIdentity --theorem ExampleProject.EchoIdentity \
  --against "$work/problem.json" --json
```

Require exit 0, `verdict = verified`, `scope = approved_problem` and `approvedProblemMatched = true`.
This mode requires the same specification modules, paths, bytes, options and pinned imports.
It rebuilds those modules from the reference before compiling solution sources. It compares the
actual problem and its loaded closure to the reference. Even a comment edit inside this closure
requires renewed review. Helpers, notes and proofs outside it can evolve freely. Deliberate
problem holes can still be filled by the submission. Fix any choice that needs author approval
in the specification itself.

## Read the result

`--json` emits a single object on stdout. Reject an unexpected exit status, schema, scope, digest
or declaration identity. Errors include `phase` and `diagnostic`. Diagnostics can contain untrusted
compiler text. The following are representative cases.

| Exit | Meaning | Examples |
| --- | --- | --- |
| 0 | The requested operation succeeded | `verified` for a proof, `checked_problem` for a snapshot |
| 1 | Candidate rejected | Lean type error, wrong owner or data, problem mismatch, kernel replay failure, forbidden axiom |
| 2 | No verdict on the proof | Bad arguments, unsupported layout, missing pin or reference, isolation failure, timeout, invalid evidence |

`coreRevision` records the installed revision or a content identifier outside Git. `coreDigest`
hashes the actual Lean library sources, toolchain pin and package metadata. `verifierDigest` identifies
the CLI, Python verifier and Lake resolver. `sourceDigest` includes the staged source and configuration
of the project and its local dependencies. `dependencyDigest` includes locked inputs and local
dependency content. `resolvedModulesDigest` covers the selected project closure with its effective
options. Cache files, reports and Markdown notes do not establish a verdict. Recheck from source
at any time. `replayed` and `replayedModules` give actual replay coverage. `axioms` lists the
standard axioms used by the proof. Submission premises are terms in the problem's registry,
separate from Lean axioms.

For a successful submission, `paper.mode` is `trace` or `equations`. In the second case
the checker extracts the parameter equations and each algorithm's domain, arguments,
draws, bindings, calculation and outputs from the replayed book. Axiom collection starts
at both the theorem and the submitted data. This covers presentation proofs even when
the requirement proof does not depend on them. A local report can compare the ordered
formulas using `--verdict`. Both paths use the same reviewed LaTeX printer. The proof
covers the calculation and its layout. The typeset notation requires human review.
Treat that JSON as caller-supplied evidence and check its
provenance separately. [Paper review](PAPER.md) describes the remaining human checks.

`sigaba verify --module M --theorem U` recognizes installed `SigabaNeoStd.*` and
`SigabaNeoDSL.*` submissions when you omit `--project` or select the Core installation
itself. Build the module first. The checker replays the installed declarations. It does
not rebuild them from the current source files. An explicit external `--project DIR`
always selects that project. Only external projects support `--against` and `--dependency`.
See [the Regev and ExpLUT commands](PAPER.md#read-an-example) for both paths.

`sigaba statement submission --import M --theorem U --check` invokes the same verifier
with one declaring import. Without `--check`, the command emits source.
`--name`, repeated imports, and `--out` for a generated target belong to source generation.

## Supported inputs and limits

- An external package must require the chosen Core (directly or through a local dependency). Use one `lakefile.toml` or
  `lakefile.lean`, a matching `lean-toolchain` and an up-to-date standard Lake manifest. Use
  ordinary `lean_lib` modules and dotted identifiers. Both package and library source directories
  may be non-default. Avoid overlapping library roots, escaped names, symlinks and modules that
  shadow a provisioned library.
- The Core manifest fixes the available Git dependencies. Other packages must use ordinary
  local path dependencies. An external directory needs an explicit `--dependency Name=/absolute/path`
  for each package outside the project. Grant only directories you intend to share with build code.
  Every imported local module is rebuilt and replayed. No external package becomes trusted by name.
- Lake resolves the workspace in isolation. Verification compiles the import closure with the
  pinned Lean compiler. Each compiler sees a single source file and has a private output
  directory. Builds run serially by default. With `--jobs N`, up to N independent modules at
  the same dependency level can compile concurrently. The verifier freezes their checked output
  files only after all compilers at that level have exited. All approved modules are frozen
  before any submission module starts. The same timeout covers the entire verification.
  Generated sources, custom build steps, native
  plugins, extra compiler flags, custom manifests, external data files and arbitrary Git packages
  are outside the supported subset. Provision any additional pinned library modules in the trusted
  checkout before verifying a project that imports them.
- The source budget is 5,000 files, 8 MiB per file and 96 MiB total. References are limited to
  128 MiB. The default timeout is 900 seconds. Use `--timeout SECONDS` to bound longer or shorter
  checks. Run the verifier under external memory, process and disk limits for untrusted workloads.
- A verified result covers the selected `Submission.Goal`. The DSL also requires a formula
  and proof for each algorithm in `costs` and generates `U.costs`. Ranking checks
  this evidence separately against the submission. Evaluation of later eligibility and ranking uses the selected schedule. See
  [the trust boundary](DESIGN.md) and [the submission definitions](PRIMITIVES.md).

## Container

Build the standalone image with Docker BuildKit supporting symbolic `COPY --chmod`.
Use the Core checkout as the build context. Only the toolchain, library sources, package
pins and verifier enter it. The build fetches dependencies and then compiles with networking off.
A missing optional cache is filled from the pinned sources.
The image builds Core, DSL, Std and SigabaNeoLatex along with their upstream modules.
It checks that the non-root runtime user can read the installed library artifacts.
If your project imports other modules from a pinned dependency, add those Lake targets
to the offline build step when preparing your image. A missing import is a setup error.

```sh
docker build -f docker/Dockerfile -t sigaba-local .
python3 -B tests/container_smoke.py sigaba-local
```

Run these commands in the Core checkout. If you prepared and reviewed the example snapshot
above, append `--against "$work/problem.json"` to the smoke test. This mounts that file
read-only, checks its approval digest and compares the two scopes' proof evidence.

The smoke test checks Docker's actual build context against the list of verifier inputs.
It mounts a fresh project read-only at `/project`, runs the diagnostic, verifies the
external theorem, and checks that a type-correct imitation is rejected in the binding phase.
The image entry point is `sigaba`. The example uses a Lake path dependency on `/core` in both its
configuration and lock. The image has no Core Git checkout and reports its content digest. For
a Git-pinned consumer, use a matching Git checkout of the CLI on the host.

Nested Bubblewrap needs user namespaces and private mounts. The smoke test uses container-local
`seccomp=unconfined` and `apparmor=unconfined` for this purpose. These relax two outer filters.
Use the example only on a host that permits this, or supply compatible local profiles. It runs
as a non-root user with all capabilities dropped, no new privileges, no network, a read-only
root, a temporary filesystem and a process limit. Share no host credentials or runtime sockets.
If nested isolation is unavailable, `doctor` or verification fails with exit 2.
