import SigabaNeoStd.Lattices.GPU.Run.Automorphism.Values
import SigabaNeoStd.Lattices.GPU.Run.Pointwise
import SigabaNeoStd.Lattices.GPU.Decode.Automorphism
import SigabaNeoStd.GPU.PTX.Block.Division
import SigabaNeoStd.GPU.PTX.Words

namespace SigabaNeo.Lattices.GPU.Automorphism
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

abbrev Layout := PtxHeapLayout 2 1
abbrev GridId (p : Param) := Pointwise.Id p.count
abbrev code := automorphism_prog.decoded.body

abbrev Device (p : Param) (P : Machine (GridId p)) (L : Layout) (k x : ByteArray) :=
  Pointwise.Device P code L p.params ![k,x] false

def atEnd (L : Layout) (i slot : ℕ) : SymRegs :=
  [(26,u slot),(13,u i),(21,u (L.outAddrs 0)),(22,u (L.inAddrs 1))]

def skip (d : ℕ) : UInt64 := if 2^d < 2 then 1 else 0

def carry (later : Bool) (p : Param) (L : Layout) (k : UInt64) (i : ℕ) : SymRegs :=
  if later then (30,skip p.depth)::(7,u p.degree)::atEnd L i (p.slot i)
  else [(13,u i),(7,u p.degree),(19,k),(21,u (L.outAddrs 0)),(22,u (L.inAddrs 1))]

def first (p : Param) (L : Layout) (k : UInt64) (i : ℕ) :=
  (26,u (p.slot i))::carry false p L k i

def second (p : Param) (L : Layout) (k : UInt64) (i : ℕ) :=
  (44,p.exponent k i)::carry true p L k i

def outputRegs (p : Param) (L : Layout) (k : UInt64) (i : ℕ) :=
  (48,u (p.sourceSlot k i))::atEnd L i (p.slot i)

def mid (p : Param) (L : Layout) (k : UInt64) (i : ℕ) :=
  (31,p.odd i)::(30,skip p.depth)::first p L k i


end SigabaNeo.Lattices.GPU.Automorphism
