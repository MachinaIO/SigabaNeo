# Prepare a problem for review

Start with the intended primitive and its source definition. If either is missing, ask
for the primitive and the paper, standard or definition section. Identify the version
and the exact passages used. When details are ambiguous, present the alternatives and
their effect on the statement to the author. Keep unresolved choices visible.

## Translate the definition

- Match each type, domain restriction, encoding and failure case. Identify public
  parameters, their size schedules, and which representations the submission can choose.
- List each algorithm's inputs, outputs and access to randomness. Distinguish deterministic
  algorithms from randomized ones. Check the order of interactions, the visible transcript,
  allowed queries, repeated calls and abort conditions.
- State each correctness and security requirement in words with its quantifier order.
  Include the resource model, probability bounds, asymptotic targets and the role of each
  premise. Algorithms and adversaries are circuit programs whose cost is computed from the
  circuit, so a problem never states algorithm costs; fix the input sizes, the encoding and
  the query charges of every allowed oracle (its `cost` block).
- Check existing declarations for an exact match. Use `sigaba primitive` for the interface
  and requirements, then `sigaba problem` for the selected parameters, allowed oracles,
  named assumptions and initial strengths. Fix choices that affect the author's intent.
  Mark only deliberately open choices with `?`; `implementation := ?` is always open and a
  `cost … := ?` hole is rejected. Keep submission proofs and implementations
  outside the specification's import closure. Put shared schedules under the problem,
  such as `BitPKE/Parameters.lean`. Follow the [layout check](standard-library.md) and
  inspect the resulting imports before requesting review. See [DSL](dsl.md).

## Review the resulting proposition

Read the generated definitions back to the author, including the registry, every hole
and any departure from the source. Use `#sigaba_show` and Lean's `#print` to examine the
declarations. Check whether a constant or empty implementation could pass, whether
the premises can hold together, and whether the bounds can be satisfied. Small sanity
lemmas help expose missing conditions. The teaching example has two requirements equal
to `True` and illustrates syntax only.

From clean, independently obtained sources, prepare a [problem snapshot](verification.md).
Review its imported modules, fixed parameters, toolchain and pins. The author decides
whether this matches the intended problem. Building, creating the snapshot and verifying
a proof cannot grant that approval. Give the verifier the reviewed file and its recorded
digest separately from the candidate.
