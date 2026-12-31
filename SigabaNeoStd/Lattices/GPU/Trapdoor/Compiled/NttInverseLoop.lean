import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttTransition
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttDevice
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseBody

/-!
# All five passes of the inverse transform
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1080000

open Transform

variable {p n : ℕ} [Fact p.Prime] {P : Machine (Block.Threads n)}
  {c : Fin n} {ρ : Regs n} {tab : Table p} {a : ℕ → ZMod p}
  {x : State (Block.Threads n)}

theorem iterate (d : Device P false)
    (hρ : ∀ t, blockOf c t → below 145 (ρ t) = true)
    (start : Staged tab false c a 189 (fun t => control 0 t.2.val p (ρ t)) x) :
    ∃ z, Across P c x z ∧ Staged tab false c (tab.ascending 10 a) 410 (fun t => kept t.2.val p (ρ t)) z := by
  have code (t) : (P.env t).code = ntt_inverse_kernel.body := d.code t
  have ready (t) : Loaded P t := ⟨code t,d.window t⟩
  have turn (s : ℕ) (hs : Ownership.Pass s) (hne : s ≠ 8) :
      Transition P tab false c s (resume s) (barrier (s+2))
        (fun t => control s t.2.val p (ρ t)) (fun t => control (s+2) t.2.val p (ρ t)) := by
    intro t ht x₀ M N a₀ m o h
    refine Body.control (body tab (ready t) (by rw [← show t.1 = c from ht]; exact d.shared t) (hρ t ht) hs t.2.isLt) ?_ ?_ m o h
    · exact fun ha => enter (ready t) (hρ t ht) hs t.2.isLt ha
    · exact fun ha => next (ready t) (hρ t ht) hs hne t.2.isLt ha
  have close : Transition P tab false c 8 (resume 8) 409
      (fun t => control 8 t.2.val p (ρ t)) (fun t => kept t.2.val p (ρ t)) := by
    intro t ht x₀ M N a₀ m o h
    have hs : Ownership.Pass 8 := by simp [Ownership.Pass]
    refine Body.control (body tab (ready t) (by rw [← show t.1 = c from ht]; exact d.shared t) (hρ t ht) hs t.2.isLt) ?_ ?_ m o h
    · exact fun ha => enter (ready t) (hρ t ht) hs t.2.isLt ha
    · exact fun ha => last (ready t) (hρ t ht) t.2.isLt ha
  obtain ⟨y0,go0,a0⟩ :=
    (turn 0 (by simp [Ownership.Pass]) (by decide)).all start
  have r0 : Ready P c y0 .warp := a0.2.warp code rfl
  obtain ⟨y2,go2,a2⟩ :=
    (turn 2 (by simp [Ownership.Pass]) (by decide)).all a0.resume
  have r2 : Ready P c y2 .warp := a2.2.warp code rfl
  obtain ⟨y4,go4,a4⟩ :=
    (turn 4 (by simp [Ownership.Pass]) (by decide)).all a2.resume
  have r4 : Ready P c y4 .cta := a4.2.cta code rfl
  obtain ⟨y6,go6,a6⟩ :=
    (turn 6 (by simp [Ownership.Pass]) (by decide)).all a4.resume
  have r6 : Ready P c y6 .cta := a6.2.cta code rfl
  obtain ⟨y8,go8,a8⟩ :=
    close.all a6.resume
  have r8 : Ready P c y8 .cta := a8.2.cta code rfl
  have localSteps := consecutive d.geom (by simp [Ownership.Local] : Ownership.Local 0)
    (by simp [Ownership.Local] : Ownership.Local 2) (by simp [Ownership.Local] : Ownership.Local 4)
    go0 r0 go2 r2 go4 r4 start.1 a0.1 a2.1
  have wide6 := go6.cta d.geom (by simp [Ownership.Pass]) r6
  have wide8 := go8.cta d.geom (by simp [Ownership.Pass]) r8
  have ab := Across.thenStep localSteps wide6 start.1 a4.1
  have all := Across.thenStep ab wide8 start.1 a6.1
  refine ⟨_,all,?_⟩
  rw [tab.ascending_pass 8,tab.ascending_pass 6,tab.ascending_pass 4,
    tab.ascending_pass 2,tab.ascending_pass 0,Table.ascending]
  exact a8.resume

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
