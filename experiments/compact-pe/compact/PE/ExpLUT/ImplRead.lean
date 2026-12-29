import PE.ExpLUT.Impl.WordsReadFrame

namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo SigabaNeo.Circuit

/-- Give the reader a total shape even off the domain of its tape certificate. -/
def ReadFrame : Component := { FrameRead.component with
  meaning := fun ps xs cs =>
    FrameRead.component.meaning ps [fit (2 * par ps 0 + 1) (port xs 0)] cs }

theorem readFrame_eq {ps : List ℕ} {xs : List (List ℕ)} (h : ReadFrame.Admissible ps xs) :
    ReadFrame.meaning ps xs = FrameRead.component.meaning ps xs := by
  obtain ⟨n,x,rfl,rfl,hl,-⟩ := FrameRead.admissible h
  change FrameRead.component.meaning [n] [fit (2*n+1) x] = _
  rw [fit_of_length hl]

def ReadFrame.tm : Impl ReadFrame where
  label := "tm"
  cost := FrameRead.impl.cost
  steps := FrameRead.impl.steps
  size := FrameRead.impl.size
  tight := FrameRead.impl.tight
  shaped := by
    intro ps xs ha cs hc
    rw [readFrame_eq ha]
    exact FrameRead.impl.shaped ps xs ha cs hc
  machine := by
    obtain ⟨A,h,ht,hs⟩ := FrameRead.impl.machine
    refine ⟨A, ⟨h.halts, ?_⟩, ht, hs⟩
    intro ps xs ha
    unfold Component.law
    rw [readFrame_eq ha]
    exact h.correct ps xs ha

end AdvancedCryptography.ExpLUT.Arch
