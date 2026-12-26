# Find and reuse library results

An import names a file relative to a Lake library's source directory. Its declarations
may live in a different namespace. In the selected checkout, inspect `SigabaNeoStd.lean`
for the umbrella imports and the subdirectories of `SigabaNeoStd` for individual modules.
Use a narrow import when possible. To find all encoding modules with the shell variable
from [Installation](installation.md), run the following command.

```sh
find "$CORE/SigabaNeoStd/Encode" -name '*.lean' -print
```

For example, `SigabaNeoStd.Encode.Enum` supplies `SigabaNeo.Encode.FixedEnc`. This
example reuses the theorem for concatenating a list of fixed-length encodings.
It checks the length formula including the empty list.

```lean
import SigabaNeoStd.Encode.Enum

open SigabaNeo.Encode
#check FixedEnc.prod
#check FixedEnc.length_encList

example {α : Type} {n : ℕ} (e : FixedEnc α n) (xs : List α) :
    (e.encList xs).length = xs.length * n :=
  e.length_encList xs
```

Check this snippet with `lake env lean --stdin` in a trusted, built project. Inspect the
types and hypotheses before applying a library result. `#print axioms` helps inspect
dependencies during development. The independent check replays imported Std and DSL
modules. Make sure the selected Core checkout has built every import.

The other layers are available through ordinary imports. `SigabaNeo` provides the
submission vocabulary and the graph language (`SigabaNeo.Graph`, `SigabaNeo.Program`),
`SigabaNeoDSL` the elaborators, and `SigabaNeo.Standings` the evaluation functions for
explicitly supplied entries. `SigabaNeoStd/Graph` holds reusable IRs, example graphs and
the report command `#graph_report`. A local helper can remain in its

own module and be imported by any number of project proofs.
