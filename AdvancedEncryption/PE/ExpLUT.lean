import PE.ExpLUT.Submission
import PE.ExpLUT.SimTrapRev
import PE.ExpLUT.RunDecBad
import PE.ExpLUT.RunKeyBad

/-! # ExpLUT

Predicate encryption from lookup tables over exponents (ePrint 2026/2539 §5.1) for
`GrowingBranchingPE`, as a graph program (`PE.ExpLUT.Graph`) whose IRs are implemented by Turing
machines (`PE.ExpLUT.Impl`). The submission is `AdvancedEncryption.ExpLUT.Submission`
(`PE.ExpLUT.Submission`).

* parameters: `Dims`, `Samplers`, `Predicate`, `Bounds/*`, `Schedule`;
* graph and run laws: `IR`, `Words`, `Graph`, `Spec`, `Run*`;
* correctness: `Correct*`; attribute hiding: `Game*`, `Hiding*`;
* the reduction graph to circular Ring-LWE: `Reduction*` and `Efficient`;
* the abstract scheme: `Basic`, `Ops`, `LUT`, `Eval`, `Scheme`, `KeyGen`, `Noise`, `Sim*`, `Hyb*`.
-/
