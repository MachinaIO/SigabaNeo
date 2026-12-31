import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardLoop
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseLoop
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPhases

/-!
# The common interface of the forward and inverse barrier sequences
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

noncomputable section

variable {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc}
  {b : Ports} {f : Bool} {tab : Table p} {c : Group rows count}
  {x y : ℕ → ZMod p} {M N : Mem}

def firstPC (f : Bool) := if f then 319 else 188
def lastPC (f : Bool) := if f then 533 else 410

def entryRegs (f : Bool) (b : Ports) (p z j g : ℕ) :=
  let ρ := tailRegs f b z j g
  if f then Forward.atPass 8 g p ρ else Inverse.control 0 g p ρ

def finalRegs (f : Bool) (b : Ports) (p z j g : ℕ) :=
  let ρ := tailRegs f b z j g
  if f then Forward.kept g p ρ else Inverse.kept g p ρ

def iterations (tab : Table p) (f : Bool) (x : ℕ → ZMod p) :=
  if f then tab.descending 10 x else tab.ascending 10 x

theorem tail_bound (b : Ports) (z j g : ℕ) : ∀ r ∈ tailRegs true b z j g, r.1 < 246 := by
  simp [tailRegs]

omit [Fact p.Prime] in
/-- After filling the shared tile each lane enters the first block barrier. -/
theorem to_first (t : Id rows count) {a : Thread}
    (ha : Abs a (if f then 294 else 170)
      (finalRegs f b p (limb t.1) (poly t.1) t.2.val)) :
    let P := machine rows count packed heap f
    ∃ z, Lane P t blank M N a z blank ∧
      Abs z (firstPC f) (entryRegs f b p (limb t.1) (poly t.1) t.2.val) := by
  cases f
  · exact Inverse.start ⟨rfl,(device rows count packed heap false).window t⟩
      (ρ := tailRegs false b (limb t.1) (poly t.1) t.2.val) rfl ha
  · exact Forward.firstBarrier rfl ((device rows count packed heap true).window t)
      (tail_bound _ _ _ _) ha

theorem loop {s : State (Id rows count)} (d : Device (machine rows count packed heap f) f)
    (h : Staged tab f c x (firstPC f+1)
      (fun t => entryRegs f b p (limb c) (poly c) t.2.val) s) :
    ∃ z, Across (machine rows count packed heap f) c s z ∧
      Staged tab f c (iterations tab f x) (lastPC f)
        (fun t => finalRegs f b p (limb c) (poly c) t.2.val) z := by
  cases f
  · exact Inverse.iterate (ρ := fun t => tailRegs false b (limb c) (poly c) t.2.val)
      d (fun _ _ => rfl) h
  · exact Forward.iterate (ρ := fun t => tailRegs true b (limb c) (poly c) t.2.val)
      d (fun _ _ => tail_bound _ _ _ _) h

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
