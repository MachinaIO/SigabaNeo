import ExampleProject.Fixed

namespace ExampleProject

open SigabaNeo

/-- The extra copies give the search a measurable baseline on a one-byte input. -/
def echoCopy : Circuit.Implementation where
  name := "Repeated copy"
  buffers := [⟨"x", 1, 8⟩, ⟨"y", 1, 8⟩]
  algorithms := [
    { name := "Echo", inputs := ["x"], outputs := ["y"],
      body := .loop "i" (.add .kappa 1) (.copy { buf := "y" } { buf := "x" } 1) }]

sigaba submission EchoCopy : Fixed where
  implementation := echoCopy
  Simple assumes nothing
  Other assumes nothing
  proof
    Simple := fun _ _ _ _ _ ↦ trivial
    Other := fun _ _ _ _ _ ↦ trivial

end ExampleProject
