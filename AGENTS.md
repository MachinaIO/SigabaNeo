# Instructions for contributors

SigabaNeo supplies a Lean verification library and a one-shot command line interface.
See the [overview](README.md) and [verification guide](docs/VERIFICATION.md).

- Use ordinary Lake packages and Lean modules. Projects own their sources, proofs and notes.
  Follow the project's review policy. Coordination and publication belong to the caller.
- Keep the trusted vocabulary and checker in `SigabaNeo/Trusted`. Preserve the DSL in
  `SigabaNeoDSL` and the standard library in `SigabaNeoStd`. Generic circuit code (Components, their
  implementations and reports) belongs in `SigabaNeoStd/Circuit`, generic tape-machine code in
  `SigabaNeoStd/Machines`. Put only `sigaba primitive` declarations in `SigabaNeoStd/Primitives`.
  Keep scheme-specific code with its implementation, such as `SigabaNeoStd/Lattices/PKE/Regev`
  or `AdvancedCryptography/PE/ExpLUT`.
- Preserve the pinned toolchain and package revisions unless the change explicitly requires an
  upgrade. Review changes to the trusted base, the accepted proposition and the axiom policy.
- Give each DSL declaration its own file with the same case-sensitive name. Keep its helpers
  in the matching directory. Problems own their parameters. Avoid dependencies on a submission
  from other submissions, specifications and reusable modules. Run
  `python3 -B python/check_layout.py` before building. Follow the reported import chain to fix
  violations at their source.
- Use `lake build` for development and `sigaba verify` for an independent proof verdict. State
  whether an approved problem reference was supplied. Run `./tests/run.sh` for regressions.
- Keep all committed text in English, including documentation, code comments, docstrings,
  commit messages, branch names and review material.
- The optional documentation skill has one source under `plugin/skills/sigaba/`. Edit it directly.
  Core and the CLI must work without that directory or a client installation.

## Circuit review

- Trace the implementation from the submitted circuit or the GPU certificate to
  the actual gates. A refinement or distribution proof establishes behavior.
  Review gate growth separately, including proof-only constructions.
- Reject truth tables over data, random tapes or interaction histories, including
  enumeration to find output widths. Bound array selectors by their public
  element counts. Trace every use of a repeated stage through its callers.
  Share common work across sign branches, coefficients and output limbs.
  Check both operands of repeated products and both outputs of a butterfly.
  Test each implementation and direction, including fused stages.
  Bind computed words before routing them to individual byte stores.
- Give the cost in terms of public dimensions, operand widths and retry budgets.
  Check the NAND counts at increasing sizes in `tests/GPUCircuitCosts.lean`
  when changing a GPU circuit. Vary input lengths, digit counts, and the
  number of destinations independently. Investigate any increase before
  raising a limit.

## NanoClimb

1. Follow the [adapter guide](experiments/nanoclimb/README.md). Initialize a fresh run with
   `experiments/nanoclimb/init.py` and fix the project, submission, problem and algorithm
   order. Give each algorithm a formula and proof in the two `costs` blocks.
   Run `nanoclimb eval --cd "$run"` before starting workers.
2. Review the staged sources and brief before sending them to the chosen provider. Use
   `run --no-apply` with the requested worker and budget limits. Keep the run directory for
   its build cache and history. Inspect `status` and `eval --best` with the same `--cd "$run"`.
3. Compare exact NAND vectors in priority order. Review the winning diff, apply the selected
   files from `.nanoclimb/best/` to a copy of the project and run the layout check and
   `sigaba verify` there. Report the proof verdict separately from the search score.
