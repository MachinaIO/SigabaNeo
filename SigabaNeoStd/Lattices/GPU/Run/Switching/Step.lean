import SigabaNeoStd.Lattices.GPU.Run.Switching.Round

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! One unrolled transform interval, from the instruction just
following a CTA barrier to the next barrier. -/

def Step {m : Mode} (p : Param m) (P : Machine (GridId p)) (x : Data) (L : Layout m)
    (inv : Bool) (b : Pass) (pc n : ℕ) (before after : Coop.Regs p.grid) :=
  ∀ (t : GridId p) (s : Thread) (v : Values) (M N : Mem), Round p P x L t inv b v M N →
    Abs s pc (before t) → ∃ z,
      Lane P t (fun l => ro 1 l ∨ b.fan "smem" t.1 t.2 l) M N s z (b.fan "smem" t.1 t.2) ∧
      Abs z (pc+n) (after t)

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

variable {inv : Bool} {b : Pass} {pc n : ℕ} {before after : Coop.Regs p.grid}

theorem Step.checked (len : (((code m).drop pc).take n).length = n)
    (replay : ∀ (t : GridId p) (v : Values) (M N : Mem), Round p P x L t inv b v M N →
      evaluate true (P.env t) (ro 1) M N (((code m).drop pc).take n) (before t)
        (b.inputs inv t.1 t.2 (p.weights inv t.1) v)
        (b.writes "smem" inv t.1 t.2) (fun σ => Live σ (after t))) :
    Step p P x L inv b pc n before after := by
  intro t s v M N a hs
  have free : ∀ l, written (b.writes "smem" inv t.1 t.2) l → ¬ro 1 l := by
    rw [Pass.writes_eq]
    exact fun _ h => (h.space t.2.isLt).space.free
  have run := Block.overwrite hs (a.dev.codeEq t) (a.dev.window t) n _ _ _ len free
    (b.apart "smem" inv t.1 t.2) (replay t v M N a)
  rwa [Pass.writes_eq] at run

end SigabaNeo.Lattices.GPU.Switching
