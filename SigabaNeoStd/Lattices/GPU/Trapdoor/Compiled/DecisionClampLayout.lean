import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLex
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLower

/-! # Registers for the clamped endpoint -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Endpoints

set_option maxRecDepth 65536
set_option maxHeartbeats 13100000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def lowDigits (p : Plan) (x : ℕ) : Bindings :=
  ((List.range 8).map fun i => (if i = 6 then 1327 else if i = 7 then 1320 else 1326-i,
    Fixed.word (p.lower x) i))

def packedLo (p : Plan) (x : ℕ) : Bindings :=
  p.mode.atSite [(901,Fixed.word (p.lower x) 6),(903,(Fixed.word (p.lower x) 7 <<< 32)%2^64)]
    (p.lowDigits x)

def later (p : Plan) : Bindings := p.mode.atSite [(2,1835008)] p.keepAddr

def preCoin (p : Plan) (x y : ℕ) :=
  point (p.mode.atSite 1100 1658)
    ((p.mode.atSite 920 1344,p.coin)::(p.packedLo x ++ p.upperRegs x y ++
      p.contractWords y ++ p.later))

theorem cell_param (p : Plan) (i : ℕ) (l : Loc) (h : p.cell i l) : ¬ Word.Param l :=
  fun a => private_stable (Depot.field.private h) (.inl a)

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
