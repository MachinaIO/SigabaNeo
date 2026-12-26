# Writing and checking a construction

A reader should be able to follow an algorithm before looking at buffers and loops.
A submission can attach a mathematical construction to its graph. It opens the PDF and
the static page. Each algorithm links to its graph trace and to the Lean definitions
that interpret its symbols. The graph remains the source of all costs.

## Read an example

Run these commands at the root of a trusted checkout. The two Lake packages share their
dependencies. The examples use the declared problems. Supply a separately reviewed
problem reference to the verifier when that distinction matters.

```sh
python3 -B python/check_layout.py
lake build
(cd AdvancedEncryption && lake build)
mkdir -p out
./bin/sigaba statement submission --check --import SigabaNeoStd.Lattices.PKE.Regev \
  --theorem SigabaNeo.Lattices.PKE.Regev --jobs 4 --timeout 5400 --json > out/regev.json
./bin/sigaba graph report --project . --module SigabaNeoStd.Lattices.PKE.Regev \
  --submission SigabaNeo.Lattices.PKE.Regev --out out/regev --verdict out/regev.json --pdf
./bin/sigaba graph check-tex --project . --module SigabaNeoStd.Lattices.PKE.Regev \
  --submission SigabaNeo.Lattices.PKE.Regev --verdict out/regev.json out/regev/document.tex --json
```

For [ExpLUT](../AdvancedEncryption/PE/ExpLUT/Paper.lean), including the simulator, use
the external project.

```sh
./bin/sigaba verify --project AdvancedEncryption --module PE.ExpLUT \
  --theorem AdvancedEncryption.ExpLUT --jobs 4 --timeout 21600 --json > out/explut.json
./bin/sigaba graph report --project AdvancedEncryption --module PE.ExpLUT \
  --submission AdvancedEncryption.ExpLUT --out out/explut --verdict out/explut.json --pdf
./bin/sigaba graph check-tex --project AdvancedEncryption --module PE.ExpLUT \
  --submission AdvancedEncryption.ExpLUT --verdict out/explut.json out/explut/document.tex --json
```

Omit `--pdf` if you only need `document.tex`, `index.html`, `report.json` and `ir-diff.json`.
A TeX distribution with XeLaTeX or LuaLaTeX is required for the PDF. See the
[graph guide](GRAPH.md#reports-pages-and-diffs) for packages and diffs. Only the optional
cost calculator requires JavaScript. Compare versions by passing `--previous old/report.json`.
Review changes to the parameter schedule, formulas and bindings alongside the graph and IRs.

## Author a book

The [Regev submission](../SigabaNeoStd/Lattices/PKE/Regev.lean) imports its
[construction](../SigabaNeoStd/Lattices/PKE/Regev/Paper.lean) and selects it with
`paper := Regev.Paper.book`. Use the following layers.

1. A `Header G` begins with the security parameter. Introduce a graph size with
   `.size` and a proof of membership in the graph's size list. Use `.derived` for a
   named quantity such as the modulus of the actual ring. Use `.fixed` with proofs of
   positivity and constancy for an opaque graph size. ExpLUT uses this for the program
   width `w`, called `S` in the graph. The size appendix separately shows the value
   used by the evaluator. Each defining equation proves that its
   right-hand side evaluates to the declared value for every size. Later lines can refer
   to earlier values. For example, the Regev graph multiplies three copies of
   `κ + 1`, while the construction writes a cube. A proof connects the two.
2. For each algorithm, provide a named `Model` indexed by size. Declare the input type,
   the draw type, the typed context, the result type, the framed or bare arguments, one
   interpretation of the slots and a packer. The packer receives the calculated result.
   The [term language](../SigabaNeo/Trusted/Paper/Term.lean) derives evaluation and
   notation from the same calculation. A row may introduce an intermediate, return
   a component, or return a component that subsequent rows may use.
3. Supply a named [sampler](../SigabaNeo/Trusted/Paper/Sampling.lean). A uniform
   finite draw and a draw from a nonempty finite box carry the dollar sign. An
   independent product uses the product law over the actual finite index type.
   A named distribution carries its own probability measure. In particular the ExpLUT
   ring sampler reduces independent K-bit coefficients modulo the modulus. It is
   printed with a named law. An oracle query uses the real oracle and carries its state.
4. Give each `Page G ops` a nonempty argument type at every index, one stable layout
   and a proof of its execution law. For a closed page this is equality of distributions
   of packed outputs. An interactive page includes the final oracle state in the same
   joint distribution for every oracle, state type and initial state. Use `.positive`
   when the domain starts at one. The ExpLUT key generation and decryption pages use
   this domain because their program inputs have a last layer.
5. Assemble `Book.equations` with the named header, its validity proof, the pages and
   an equality of ordered algorithm names. This includes auxiliary algorithms.
   The checker rejects a missing or reordered algorithm. Omitting `paper` selects
   `Book.trace`. The report then identifies itself as a graph trace.

Keep the parameter declaration, models and samplers in named, closed, safe definitions.
The appendix includes the header, the models, the samplers and their local helpers.
A reviewer may need to follow imported definitions in the checkout. A submission cannot
supply arbitrary TeX, macros, captions or prose to replace an equation.

## What to check

| Question | Evidence |
| --- | --- |
| Does this exact formula string recover its syntax tree? | [`Formula.parse_iff` and `latex_roundtrip`](../SigabaNeo/Trusted/Paper/Codec.lean) prove canonical readback. Extra tokens and alternative spellings are rejected. |
| Are the printed parameter equalities true? | [`Parameters.certified`](../SigabaNeo/Trusted/Paper/Parameters.lean) combines readback and the equalities and fixed size conditions for the declared sources at all indices. |
| Does the calculation agree with the graph? | [`Page.certified`](../SigabaNeo/Trusted/Paper.lean) combines readback at every declared index and the page's joint execution law. |
| Are the formulas from the selected submission? | The [checker](../SigabaNeo/Trusted/Check.lean) replays the theorem and data, checks their axiom dependencies and [reads the book](../SigabaNeo/Trusted/Paper/Inspect.lean) by kernel conversion. The successful verdict carries the ordered parameter formulas, arguments, draws, equations, outputs, slots and domains. |
| Was the TeX edited after generation? | `graph check-tex` regenerates the complete UTF-8 document and compares every byte, including the preamble, macros and appendix. With `--verdict` it also checks the declaration identifiers and ordered mathematical evidence. |
| Which parts need review? | The intended domain, input and output representations, binding functions, type class instances, names of laws, dimensions and axes, mathematical glyphs, legend, paragraph cues and the actual rendered result. |

The parser covers the closed [formula vocabulary](../SigabaNeo/Trusted/Paper/Alphabet.lean).
It recovers an untyped display tree. It does not infer types, recover arbitrary Lean code
from a PDF, or prove how a TeX engine, font or browser displays a glyph. The
[rendering library](../SigabaNeoLatex.lean) supplies the fixed macros, MathML and reading
cues. The [CLI](../python/sigaba_graph.py) composes the complete document once. A change to
an operator in the preamble can leave the body unchanged and will still fail the byte check.

`report` and `check-tex` first build the selected imports to avoid reading stale compiled
modules. They run Lean in the selected project. Only use them on a checkout
you trust to execute. The byte check never executes the supplied TeX. The verdict JSON
is supplied by the caller. Establish its provenance and compare source digests separately.
For an independent result use the [isolated verifier](VERIFICATION.md). For approval of
the problem use its reference mechanism.
