import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideSite

/-!
# The tests and corrections of the quotient digit
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Site

variable (s : Site) (w : Window) (q : UInt64) (v : Diff) (last : Bool)

def afterTest (s : Site) (last : Bool) (w : Window) (q : UInt64) (v : Diff) : SymRegs :=
  (s.pred last,nonzero v.ok) :: s.corrected last w q v

theorem checkFlag : Segment s.code s.uses (s.test last) (s.test last+1)
    (s.diff w q v) (s.afterTest last w q v) := by
  cases s <;> cases last <;> exact ⟨rfl,by live,rfl⟩

theorem checkBranch :
    s.code[s.test last+1]? = some (some (s.pred last,true),.bra (s.next last)) := by
  cases s <;> cases last <;> rfl

theorem fixDigit : Segment s.code s.uses (s.test last+1+1) (s.next last)
    (s.corrected last w q v)
    (s.corrected last w (decrement q) (restore w.d v.next v.lower v.upper)) := by
  cases s <;> cases last <;> exact ⟨rfl,by live,rfl⟩

theorem dropTest {a : Thread} {pc : ℕ} {ρ : SymRegs}
    (keep : ∀ x ∈ ρ, s.uses x.1 = false) (h : Abs a pc (s.afterTest last w q v ++ ρ)) :
    Abs a pc (s.corrected last w q v ++ ρ) := by
  apply h.sub
  exact append_live (B := s.corrected last w q v)
    (by cases s <;> cases last <;> live)
    (by cases s <;> cases last <;> rfl) keep

end Site

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
