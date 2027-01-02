import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveSite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MacResult

/-! # Verified register allocation for the two unrolled products -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


def sqSources (a : Site) : Mac.File :=
  [(a.r 350,.pair false 0),(a.r 351,.pair false 1),(a.r 357,.pair false 2)]

def mulSources (a : Site) : Mac.File :=
  [(a.r 352,.pair true 0),(a.r 353,.pair true 1),(a.r 354,.pair false 0),(a.r 355,.pair false 1)]

def sqReg (a : Site) (i : ℕ) : Reg :=
  a.r ([363,385,413,440,466,491,496,501,506,511,516,518].getD i 0)

def mulReg (a : Site) (i : ℕ) : Reg :=
  a.r ([528,545,565,584,590,596,601,603].getD i 0)

def above (a : Site) (base r : ℕ) := decide (a.r base ≤ r)

theorem squareCode (a : Site) :
    Mac.verifies ⟨6,none⟩ (above a 359) a.kernel.body (a.pc 333) 160 (sqSources a)
      (Mac.output 6 (sqReg a)) = true := by
  cases a <;> rfl

theorem productCode (a : Site) (x : ℕ) :
    Mac.verifies ⟨4,some x⟩ (above a 523) a.kernel.body (a.pc 497) 81 (mulSources a)
      (Mac.output 4 (mulReg a)) = true := by
  cases a <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
