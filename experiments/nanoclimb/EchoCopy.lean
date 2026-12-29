import SigabaNeoStd.Circuit.Direct.Copy
import ExampleProject.Fixed

namespace ExampleProject

open SigabaNeo SigabaNeo.Circuit.Direct

/-- The extra copies give the search a measurable baseline on a one-byte input. -/
def echoBody : Circuit.Node :=
  .loop "i" (.add .kappa 1) (.copy { buf := "y" } { buf := "x" } 1)

def echoCopy := Copy.program "Repeated copy" 8 echoBody

sigaba submission EchoCopy : Fixed where
  implementation := echoCopy
  controllers := fun _ _ => (copyWord 8).controller
  Simple assumes nothing
  Other assumes nothing
  proof
    realized := by
      intro k a
      cases a
      apply Copy.implements k 8 "Repeated copy" echoBody
      first
      | exact .inl rfl
      | exact .inr ⟨"i", .add .kappa 1, rfl, Nat.succ_pos k⟩
    Simple := fun _ _ _ _ _ ↦ trivial
    Other := fun _ _ _ _ _ ↦ trivial

end ExampleProject
