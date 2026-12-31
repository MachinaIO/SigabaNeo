import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttTransition
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttDevice
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardBody

/-!
# All five passes of the forward transform
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1080000

open Transform

variable {p n : ℕ} [Fact p.Prime] {P : Machine (Block.Threads n)}
  {c : Fin n} {ρ : Regs n} {tab : Table p} {a : ℕ → ZMod p}
  {x : State (Block.Threads n)}

theorem iterate (d : Device P true)
    (hρ : ∀ t, blockOf c t → (∀ r ∈ ρ t, r.1 < 246))
    (start : Staged tab true c a 320 (fun t => atPass 8 t.2.val p (ρ t)) x) :
    ∃ z, Across P c x z ∧ Staged tab true c (tab.descending 10 a) 533 (fun t => kept t.2.val p (ρ t)) z := by
  have code (t) : (P.env t).code = ntt_forward_kernel.body := d.code t
  have turn (s : ℕ) (hs : Ownership.Pass s) (hne : s ≠ 0) :
      Transition P tab true c s (resume s) (gate (s-2))
        (fun t => atPass s t.2.val p (ρ t)) (fun t => atPass (s-2) t.2.val p (ρ t)) := by
    intro t ht x₀ M N a₀ m o h
    refine Body.control (body tab (code t) (d.window t) (by rw [← show t.1 = c from ht]; exact d.shared t) (hρ t ht) hs t.2.isLt) ?_ ?_ m o h
    · exact fun ha => enterPass (code t) (d.window t) (hρ t ht) hs t.2.isLt ha
    · exact fun ha => nextBarrier (code t) (d.window t) (hρ t ht) hs hne t.2.isLt ha
  have close : Transition P tab true c 0 (resume 0) 532
      (fun t => atPass 0 t.2.val p (ρ t)) (fun t => kept t.2.val p (ρ t)) := by
    intro t ht x₀ M N a₀ m o h
    have hs : Ownership.Pass 0 := by simp [Ownership.Pass]
    refine Body.control (body tab (code t) (d.window t) (by rw [← show t.1 = c from ht]; exact d.shared t) (hρ t ht) hs t.2.isLt) ?_ ?_ m o h
    · exact fun ha => enterPass (code t) (d.window t) (hρ t ht) hs t.2.isLt ha
    · exact fun ha => finalBarrier (code t) (d.window t) (hρ t ht) t.2.isLt ha
  obtain ⟨y8,go8,a8⟩ :=
    (turn 8 (by simp [Ownership.Pass]) (by decide)).all start
  have r8 : Ready P c y8 .cta := a8.2.cta code rfl
  obtain ⟨y6,go6,a6⟩ :=
    (turn 6 (by simp [Ownership.Pass]) (by decide)).all a8.resume
  have r6 : Ready P c y6 .cta := a6.2.cta code rfl
  obtain ⟨y4,go4,a4⟩ :=
    (turn 4 (by simp [Ownership.Pass]) (by decide)).all a6.resume
  have r4 : Ready P c y4 .warp := a4.2.warp code rfl
  obtain ⟨y2,go2,a2⟩ :=
    (turn 2 (by simp [Ownership.Pass]) (by decide)).all a4.resume
  have r2 : Ready P c y2 .warp := a2.2.warp code rfl
  obtain ⟨y0,go0,a0⟩ :=
    close.all a2.resume
  have r0 : Ready P c y0 .cta := a0.2.cta code rfl
  have localSteps := consecutive d.geom (by simp [Ownership.Local] : Ownership.Local 4)
    (by simp [Ownership.Local] : Ownership.Local 2) (by simp [Ownership.Local] : Ownership.Local 0)
    go4 r4 go2 r2 go0 r0 a6.1 a4.1 a2.1
  have wide6 := go6.cta d.geom (by simp [Ownership.Pass]) r6
  have wide8 := go8.cta d.geom (by simp [Ownership.Pass]) r8
  have ab := Across.thenStep wide8 wide6 start.1 a8.1
  have all := Across.thenStep ab localSteps start.1 a6.1
  refine ⟨_,all,?_⟩
  rw [tab.descending_pass 8,tab.descending_pass 6,tab.descending_pass 4,
    tab.descending_pass 2,tab.descending_pass 0,Table.descending]
  exact a0.resume

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
