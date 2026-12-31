import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitRead
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitStore

/-!
# Warp and lane predicates of the three shared reads
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (f : Form) (base w : ℕ) (a b : Values) (block : ℕ) (p : UInt64)

theorem firstLoadSite : LoadSite (program f base w).body 187 5 205
    (waitFirst a b block) firstLoad firstResult (gatherFrame a b block) := by
  cases f <;> exact ⟨fun _ => ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩,
    fun _ => rfl,rfl,fun _ => ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩,
    fun _ => rfl,rfl,rfl,rfl,fun _ _ _ _ _ _ mem => ⟨rfl,mem,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩⟩

theorem crossLoadSite : LoadSite (program f base w).body 384 2 411
    (Refill.list (later b p)) crossLoad crossResult (later b p) := by
  cases f <;> exact ⟨fun _ => ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩,
    fun _ => rfl,rfl,fun _ => ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩,
    fun _ => rfl,rfl,rfl,rfl,fun _ _ _ _ _ _ mem => ⟨rfl,mem,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩⟩

theorem highLoadSite : LoadSite (program f base w).body 566 2 605
    (Refill.list (later b p)) highLoad highResult (later b p) := by
  cases f <;> exact ⟨fun _ => ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩,
    fun _ => rfl,rfl,fun _ => ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩,
    fun _ => rfl,rfl,rfl,rfl,fun _ _ _ _ _ _ mem => ⟨rfl,mem,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
