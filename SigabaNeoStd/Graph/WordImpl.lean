import SigabaNeoStd.Graph.WordImpl.AddMod
import SigabaNeoStd.Graph.WordImpl.SubMod
import SigabaNeoStd.Graph.WordImpl.MulMod
import SigabaNeoStd.Graph.WordImpl.MulAddMod
import SigabaNeoStd.Graph.WordImpl.ButterflyGS
import SigabaNeoStd.Graph.WordImpl.ButterflyCT

/-!
# Column implementations of the word IRs

`AddMod.columns`, `SubMod.columns` (`Θ(w)`), `MulMod.columns`, `MulAddMod.columns`,
`ButterflyGS.columns`, `ButterflyCT.columns` (`Θ(w²)`): each a fixed, data-oblivious tape program of
column primitives (`SigabaNeoStd.Machines.Prog.WordModBlocks`), compiled to a machine of an IR by
`SigabaNeo.Tape.Prog.irMachine`, with its exact running time, correctness and tight bound proved.
-/
