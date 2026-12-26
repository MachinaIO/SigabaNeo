# Instructions for contributors

SigabaNeo supplies a Lean verification library and a one-shot command line interface.
See the [overview](README.md) and [verification guide](docs/VERIFICATION.md).

- Use ordinary Lake packages and Lean modules. Projects own their sources, proofs and notes.
  Follow the project's review policy. Coordination and publication belong to the caller.
- Keep the trusted vocabulary and checker in `SigabaNeo/Trusted`. Preserve the DSL in
  `SigabaNeoDSL` and the standard library in `SigabaNeoStd`. Generic graph code (IRs, their
  implementations and reports) belongs in `SigabaNeoStd/Graph`, generic tape-machine code in
  `SigabaNeoStd/Machines`.
- Preserve the pinned toolchain and package revisions unless the change explicitly requires an
  upgrade. Review changes to the trusted base, the accepted proposition and the axiom policy.
- Use `lake build` for development and `sigaba verify` for an independent proof verdict. State
  whether an approved problem reference was supplied. Run `./tests/run.sh` for regressions.
- Keep all committed text in English, including documentation, code comments, docstrings,
  commit messages, branch names and review material.
- The optional documentation skill has one source under `plugin/skills/sigaba/`. Edit it directly.
  Core and the CLI must work without that directory or a client installation.
