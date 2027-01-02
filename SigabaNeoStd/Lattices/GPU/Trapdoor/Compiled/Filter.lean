import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterGate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterTaylor
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterSquare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterUpper
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterLower

/-! # The binary64 rejection filter at every sampler call site -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 6100000


variable {T : Type} {P : Machine T} {t : T} {a : Site} {p : PrefixBits}
  {l h b v z : ℕ} {M N : Mem}


/-- In particular, a tie goes to the integer fallback in the calling kernel. -/
theorem run (u : At a P t) (hb : b ≤ 16) (ends : Endpoints l h) :
    Step a P t M N (a.start l h b v p) (a.result b v p (PTX.test l h (a.index b) p)) := by
  change Step a P t M N _ (a.result b v p
    (if a.index b = 16 ∨ ge64 l = 1 then some false
     else if lt64 h = 0 then if p.val = 0 then none else some false
     else if rejected l h (a.index b) p = 1 then some false
     else if detected l h (a.index b) p = 1 then some true else none))
  by_cases e : a.index b = 16 ∨ ge64 l = 1
  · rw [ite_eq_left e]
    exact early u ((reject_eq a hb).trans (decide_eq_true e))
  rw [ite_eq_right e]
  have onward := (reject_eq (l:=l) a hb).trans (decide_eq_false e)
  by_cases large : lt64 h = 0
  · rw [ite_eq_left large]
    exact high u onward large
  rw [ite_eq_right large]
  have d := ends.defined ((keepBound a b hb).lt_of_ne (fun eq => e (.inl eq)))
    (fun eq => e (.inr eq)) large
  refine (enter u onward large).before ((polynomial u d).before ((squareUpper u d).before ?_))
  by_cases gt : rejected l h (a.index b) p = 1
  · rw [ite_eq_left gt]
    exact rejectUpper u d (decide_eq_true gt)
  rw [ite_eq_right gt]
  exact (passUpper u d (decide_eq_false gt)).before (compareLower u d)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen
