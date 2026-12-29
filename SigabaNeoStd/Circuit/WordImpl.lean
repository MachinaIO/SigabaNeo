import SigabaNeoStd.Circuit.WordImpl.AddMod
import SigabaNeoStd.Circuit.WordImpl.SubMod
import SigabaNeoStd.Circuit.WordImpl.MulMod
import SigabaNeoStd.Circuit.WordImpl.MulAddMod
import SigabaNeoStd.Circuit.WordImpl.ButterflyGS
import SigabaNeoStd.Circuit.WordImpl.ButterflyCT

/-!
# Column implementations of the word Components

`AddMod.columns`, `SubMod.columns` (`Θ(w)`), `MulMod.columns`, `MulAddMod.columns`,
`ButterflyGS.columns`, `ButterflyCT.columns` (`Θ(w²)`): each a fixed, data-oblivious tape program of
column primitives (`SigabaNeoStd.Machines.Prog.WordModBlocks`), compiled to a machine of a Component by
`SigabaNeo.Tape.Prog.componentMachine`, with its exact running time, correctness and tight bound proved.
-/
