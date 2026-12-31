import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideSite

/-!
# The speculative quotient and the three-word subtraction
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Site
variable (s : Site) (w : Window) (a b c q : UInt64)

/-- The same word expression is evaluated under three different
allocations. The matrix kernel discards the quotient after the loop. -/
theorem propose : Segment s.code s.uses s.start s.multiply (s.initial w a b c)
    (s.trial w a b c (estimate (s.divisor w.d) w.k a b c) (s.divisor w.d)) := by
  cases s <;> exact ⟨rfl,by live,rfl⟩

theorem times : Segment s.code s.uses s.multiply s.subtract (s.trial w a b c q w.d)
    (s.product w a b c q (products q w.d)) := by
  cases s <;> exact ⟨rfl,by live,rfl⟩

theorem minus (x y z : UInt64) :
    Segment s.code s.uses s.subtract (s.test false) (s.product w a b c q (x,y,z))
      (s.diff w q (difference a b c x y z)) := by
  cases s <;> exact ⟨rfl,by live,rfl⟩

end Site

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
