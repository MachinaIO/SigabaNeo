# Read a DSL submission

Import `SigabaNeoDSL` for the syntax. Use ordinary Lean namespaces, definitions and lemmas
for shared material. The five declaration headers are parameterless.

| Form | What it supplies |
| --- | --- |
| `sigaba primitive` | Slots, types, given inputs, algorithms, games and requirements |
| `sigaba assumption` | An assumption family with its settings and game |
| `sigaba oracle` | Public and private algorithms, query costs and required properties |
| `sigaba problem` | Fixed settings, explicit holes, allowed oracles and assumptions with initial strengths |
| `sigaba submission` | A choice for each hole, costs, per-requirement premises and a closed proof |

## A problem and its result

The [prepared project](installation.md) uses `SigabaNeo.DSL.Tests.Example`. Its randomized
`Echo` algorithm takes and returns a message. Both requirements are `True`. This example
proves a genuine cost bound but gives no functional guarantee about the output.
`ExampleProject.Parameters` defines `Message` as `Bool`. The problem file fixes the message
type and deliberately leaves the implementation and cost open.

```lean
import SigabaNeoDSL.Tests.Examples
import ExampleProject.Parameters

namespace ExampleProject
open SigabaNeo.DSL.Tests

-- The DSL's teaching primitive has two trivial requirements and one real cost obligation.
sigaba problem Fixed : Example where
  Msg := Message
  implementation := ?
  cost Echo := ?

end ExampleProject
```

In `ExampleProject.Result` the submission uses two named results from another file.
`boundedCost` applies the existing `idle_cost` theorem to the query prices for this submission.

```lean
import ExampleProject.Spec
import ExampleProject.Lemmas

namespace ExampleProject
open SigabaNeo.DSL.Tests

sigaba submission result : Fixed where
  implementation := idleImpl 0
  cost
    Echo := bounded
  Simple assumes nothing
  Other assumes nothing
  proof
    Simple := fun _ _ _ _ ↦ simple
    Other := fun _ _ _ _ ↦ trivial
    cost Echo := boundedCost result.data.oracle.queryCost

end ExampleProject
```

The generated `ExampleProject.result.data` supplies the typed choices. The target is
`Submission.Goal Fixed Fixed.assumptions result.data` in the appropriate namespace. It
requires `Spec` and initial validity of the declared premises. A theorem of type
`A → B → Goal` is a conditional lemma. To use it for a closed result, supply proofs of
both premises. The verifier also checks the actual data, target and declaring module.

To inspect the example in a trusted project after `lake build`, run the following command.

```sh
lake env lean --stdin <<'LEAN'
import ExampleProject.Result
#sigaba_show ExampleProject.Fixed
#check ExampleProject.result.data
#print ExampleProject.result.target
#check ExampleProject.result
LEAN
```
