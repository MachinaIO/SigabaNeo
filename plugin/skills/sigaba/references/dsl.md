# Read a DSL submission

Import `SigabaNeoDSL` for the syntax. Use ordinary Lean namespaces, definitions and lemmas
for shared material. The five declaration headers are parameterless. Each uses the exact
file name without `.lean`, including case. Declare `Fixed` in `Fixed.lean` and `EchoIdentity`
in `EchoIdentity.lean`. Use one simple, descriptive name per file. Put helper modules
under `EchoIdentity/` and keep `Fixed` independent of that directory. A surrounding Lean
namespace supplies qualification. Follow the [layout check](standard-library.md) before building.

| Form | What it supplies |
| --- | --- |
| `sigaba primitive` | Slots, types, given inputs, algorithms, games and requirements |
| `sigaba assumption` | An assumption family with its settings and game |
| `sigaba oracle` | Public and private algorithms, query costs and required properties |
| `sigaba problem` | Fixed settings, explicit holes, allowed oracles and assumptions with initial strengths |
| `sigaba submission` | A choice for each hole, an implementation circuit, premises, all NAND formulas and their proofs |

Implementations, adversaries and reductions are circuit programs. A submission's
`implementation := G` is one `Circuit.Implementation`, usually written with the
`circuit "title"` term, with one algorithm named after each algorithm of the primitive.
Costs are never declared: the metrics `W`, `L` and `S` and their orders are computed from
the circuit. See the Core checkout's `docs/CIRCUIT.md` and `docs/DSL.md`.

## A problem and its result

The [prepared project](installation.md) uses `SigabaNeo.DSL.Tests.Example`. Its randomized
`Echo` algorithm takes and returns a message. Both requirements are `True`, so the example
gives no functional guarantee about the output.
`ExampleProject.Parameters` defines `Message` as `Bool`. The problem file fixes the message
type and leaves the implementation open; every problem does.

```lean
import SigabaNeoDSL.Tests.Examples
import ExampleProject.Parameters

namespace ExampleProject
open SigabaNeo.DSL.Tests

-- The DSL's teaching primitive has two trivial requirements.
sigaba problem Fixed : Example where
  Msg := Message
  implementation := ?

end ExampleProject
```

In `ExampleProject.EchoIdentity` the submission uses the circuit `idleCircuit`, whose `Echo`
algorithm does nothing, and a named result from another file.

```lean
import ExampleProject.Fixed
import ExampleProject.Lemmas

namespace ExampleProject
open SigabaNeo.DSL.Tests

sigaba submission EchoIdentity : Fixed where
  implementation := idleCircuit
  costs
    Echo := 0
  Simple assumes nothing
  Other assumes nothing
  proof
    costs
      Echo := .of_forall fun _ ↦ rfl
    Simple := fun _ _ _ _ _ ↦ simple
    Other := fun _ _ _ _ _ ↦ trivial

end ExampleProject
```

The `costs` block gives a `Size` expression for each algorithm, including helpers.
Use `κ` for the index. Share expressions with `let` before the algorithm rows,
for example `let d := (κ + 1) ^ 3`. These bindings are local to the first block.
The second `costs` block matches proofs to formulas by name.
The DSL generates `EchoIdentity.costs`. An empty body uses no NAND gates.

The generated `ExampleProject.EchoIdentity.data` supplies the typed choices. The target is
`Submission.Goal Fixed Fixed.assumptions EchoIdentity.data` in the appropriate namespace. It
requires `Spec` (the generic rules of the circuit, determinism of the algorithms that are not
`randomized`, and every requirement) and initial validity of the declared premises. The proof
block may prove the first two with `circuit :=` and `deterministic :=`; both default to
`by decide`. A theorem of type

`A → B → Goal` is a conditional lemma. To use it for a closed result, supply proofs of
both premises. The verifier also checks the actual data, target and declaring module.

To inspect the example in a trusted project after `lake build`, run the following command.

```sh
lake env lean --stdin <<'LEAN'
import ExampleProject.EchoIdentity
#sigaba_show ExampleProject.Fixed
#check ExampleProject.EchoIdentity.data
#print ExampleProject.EchoIdentity.target
#check ExampleProject.EchoIdentity
LEAN
```
