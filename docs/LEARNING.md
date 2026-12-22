# Local benchmark checks

The Lean benchmark vocabulary and checker remain available for explicitly supplied
fixtures. These checks are separate from the [closed submission verifier](VERIFICATION.md).
Core supplies no evaluation service, hosted curriculum, account or automatic task selection.

[Benchmark](../SigabaNeo/Trusted/Benchmark.lean) defines a `Family` with a task type,
encoding, decoding, solvability and an equivalence relation. A `Certified` generator
produces solvable tasks at each level and bounds the number of seeds producing any
one equivalence class. `Target` asks for solvability of the decoded descriptor. An
undecodable descriptor has a false target.

[GeneratorCheck](../SigabaNeo/Trusted/GeneratorCheck.lean) exposes separate commands.

| Command | Purpose | Output |
| --- | --- | --- |
| `#sigaba_generator_check` | Check a generator certificate for a library family | `generator-result.json` |
| `#sigaba_generator_sample` | Compute the sample and check the encoding equality | `sample-result.json` |
| `#sigaba_generator_link` | Independently check a supplied descriptor for that seed | `link-result.json` |
| `#sigaba_task_check` | Check the exact target and enforce excluded module prefixes | `task-result.json` |

Sampling runs compiled code. Use the separate link check before relying on the output.
A bound on collisions for a given family and uniform seeds says nothing about the
diversity of solution methods. The small fixtures exercise the checks.

The [regression suite](../python/tests/test_benchmark.py) builds trusted test fixtures
in temporary Lake workspaces. Run it from a provisioned checkout with the following
command. Allow several GiB per Lean process.

```sh
./tests/run.sh -j 2 --inner 1 test_benchmark
```
