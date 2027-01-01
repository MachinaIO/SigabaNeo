import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWord
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillFrame

/-!
# The shifted comparison operand and the full unshifted request
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The eleven sum words must survive every fast comparison for a possible tie. -/
def sumWords (acc : ℕ) : SymRegs :=
  (List.range 11).map fun k => (Refill.sumReg k,u (Fixed.word acc k))

/-- Stack pointers, the unshifted sum and the eight words used in the comparison. -/
def mulKeep (x acc : ℕ) (a b : UInt64) : SymRegs :=
  (536,u (Fixed.word x 0))::(540,u (Fixed.word x 1))::(544,u (Fixed.word x 2))::
    (548,u (Fixed.word x 3))::(552,u (Fixed.word x 4))::(556,u (Fixed.word x 5))::
    (560,u (Fixed.word x 6))::(564,u (Fixed.word x 7))::(6,a)::(7,b)::sumWords acc

/-- The seven widened inputs are reused by the addition and the subtraction. -/
def widened (x : ℕ) : SymRegs :=
  [(577,low32 (u (Fixed.word x 0))),(585,low32 (u (Fixed.word x 1))),
   (595,low32 (u (Fixed.word x 2))),(605,low32 (u (Fixed.word x 3))),
   (615,u (Fixed.word x 4)),(625,u (Fixed.word x 5)),(635,u (Fixed.word x 6))]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
