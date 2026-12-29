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
dependencies during development. The independent check replays imported Std, DSL and
SigabaNeoLatex modules. Make sure the selected Core checkout has built every import.

Import `SigabaNeoStd.Primitives.PublicKeyEncryption` for the interface alone. For the
one-bit problem and its implementation, see `SigabaNeoStd.Lattices.PKE.BitPKE` and
`SigabaNeoStd.Lattices.PKE.Regev`. The `Primitives` directory contains only primitive
declarations. Look in `Oracles` for oracle definitions and `Crypto` for shared constructions
and proofs.

`SigabaNeo.Trusted` defines the Component contract, circuit language and cost rules. `SigabaNeoDSL`
provides the elaborators. `SigabaNeoStd.Circuit` supplies reusable operations, composition
lemmas and `#circuit_report`. `SigabaNeoStd.Machines` supplies tape programs. Keep a
project-specific machine or circuit with the submission that uses it.

## Check the module layout before building

Use the trusted checkout selected during [installation](installation.md). Check the
directory containing the project's Lean module roots. Use the source directory for
a project that sets `srcDir`.

```sh
python3 -B "$CORE/python/check_layout.py" --project .
```

For changes to the repository itself, run `python3 -B python/check_layout.py` at its root.
This checks Core, DSL, SigabaNeoLatex, Std and AdvancedCryptography. The script reads
sources and ignores hidden build directories. It never runs a project's Lake configuration.
A failed check exits nonzero. For an import violation, follow the printed chain and
replace the first overly broad import or move the shared definition to its owner. Run
the check again.

| Owner | Location and dependency rule |
| --- | --- |
| Trusted vocabulary and checker | `SigabaNeo/Trusted` owns the accepted proposition, circuit semantics and cost rules. Core has no dependency on the other SigabaNeo libraries. |
| Rendering | `SigabaNeoLatex` reads Core's mathematical vocabulary. Std circuit reports use it to render the construction. |
| DSL | `SigabaNeoDSL` elaborates the five declarations without importing Std. |
| Primitive | Use `SigabaNeoStd/Primitives/<Name>.lean` for one `sigaba primitive <Name>`. Keep helpers, proofs and implementations separate. |
| Oracle | Put the definition in `SigabaNeoStd/Oracles/<Name>.lean` and its implementation under `<Name>/`. |
| Assumption or problem | Use its own named module. Import the definitions and parameters it needs. Keep submission-specific helpers out of its imports. |
| Submission | Put `sigaba submission Regev` in `Lattices/PKE/Regev.lean` and implementation modules under `Regev/`. Another submission must not import that tree. |
| Shared code | Use `Circuit` for general operations and circuit proofs and `Machines` for tape programs. Neither may import a scheme implementation. |

Name each declaration after its case-sensitive file stem. Keep `Primitives.lean` and
`Oracles.lean` synchronized with their public modules. Use narrow imports in a submission,
since an umbrella can pull in a different implementation transitively. The source check
enforces repository conventions. Lean and the [independent verifier](verification.md)
check the actual declarations and proofs.
