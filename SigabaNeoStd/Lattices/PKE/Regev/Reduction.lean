import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Assemble
import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Oracle
import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Setup
import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Interp
import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Cost

/-!
# The IND-CPA reduction of the Regev graph

`reduction κ A b` (`SigabaNeoStd.Lattices.PKE.Regev.Reduction.Graph`) is a graph program without
oracle channels. Its graph contains the adversary's graph, renamed, with every oracle node replaced
by a subgraph that simulates the challenger and the lazy random oracle from an LWE pair, over a
table of slots kept in the graph's own buffers. This file proves:

* `reduction_realizes`: its run on the encoded LWE pair is the adversary's run against the
  simulated game (`Realizes`), assembled in `SigabaNeoStd.Lattices.PKE.Regev.Reduction.Assemble` from
  the simulation of each node (`Reduction.Sim`), of each replaced oracle node (`Reduction.Oracle`),
  of the setup (`Reduction.Setup`) and the interpretation of the trusted handler
  (`Reduction.Interp`);
* `efficient`: with the polynomial cost bound (`Reduction.Cost`), the statement `Efficient`.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Graph.Ops SigabaNeo.Graph.Ports SigabaNeo.Graph.OracleXf

open Red

/-- The reduction runs the simulated game. -/
theorem reduction_realizes (κ : ℕ) (A : Program 5) (b : Bool) :
    Realizes κ A b (reduction κ A b) :=
  realizes_of (fun O => φA O) (fun O _ x st => φA_run O x st) hom_handler_A φB
    (fun x => φB_run x) hom_handler_B oracleGoal setupGoal κ A b

/-- Both simulations are graph programs costing at most a factor `F κ ≤ 2^{28 κ}` more than the
adversary. -/
theorem efficient : Efficient :=
  efficient_of reduction_realizes costGoal

end SigabaNeo.Lattices.PKE.Regev
