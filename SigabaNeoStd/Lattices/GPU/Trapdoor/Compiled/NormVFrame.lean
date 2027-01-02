import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpReuse
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpRead
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Product128
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNormV

/-! # Registers carried across the three norm reductions -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Pass (Saved)

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def skipStore (i : ℕ) := bit (decide (i%32 ≠ 0))
def storeAt (i : ℕ) := 1024+8*(2*(i/32))
def loadAt (i : ℕ) := 1024+8*(2*i)
def noTree (i : ℕ) := bit (decide (31 < i))
def noPost (i : ℕ) := bit (decide (i ≠ 0))

def firstIn (c : ℕ) (a b : ℕ → ℤ) : Saved :=
  [(10,fun i => u (i)),
   (7,fun _ => u c),
   (32,fun i => u (lo (a i))),
   (81,fun i => u (hi (a i))),
   (82,fun i => u (lo (b i))),
   (83,fun i => u (hi (b i))),
   (2,fun i => u (i))]

def firstSync (c : ℕ) (a b : ℕ → ℤ) : Saved :=
  [(239,fun i => u (skipStore i)),
   (243,fun i => u (storeAt i)),
   (242,fun _ => 1024),
   (244,fun i => u (i)),
   (7,fun _ => u c),
   (32,fun i => u (lo (a i))),
   (81,fun i => u (hi (a i))),
   (82,fun i => u (lo (b i))),
   (83,fun i => u (hi (b i))),
   (2,fun i => u (i))]

def firstOut (c : ℕ) (a b : ℕ → ℤ) : Saved :=
  [(239,fun i => u (skipStore i)),
   (243,fun i => u (storeAt i)),
   (246,fun i => u (loadAt i)),
   (247,fun i => u (noTree i)),
   (7,fun _ => u c),
   (32,fun i => u (lo (a i))),
   (81,fun i => u (hi (a i))),
   (82,fun i => u (lo (b i))),
   (83,fun i => u (hi (b i))),
   (2,fun i => u (i))]

def crossOut (c : ℕ) (b : ℕ → ℤ) : Saved :=
  [(239,fun i => u (skipStore i)),
   (243,fun i => u (storeAt i)),
   (246,fun i => u (loadAt i)),
   (247,fun i => u (noTree i)),
   (324,fun i => u (noPost i)),
   (7,fun _ => u c),
   (82,fun i => u (lo (b i))),
   (83,fun i => u (hi (b i))),
   (2,fun i => u (i))]

def crossIn (c : ℕ) (b : ℕ → ℤ) : Saved := (338,fun _ => 1)::crossOut c b

def lastIn (c : ℕ) : Saved :=
  [(239,fun i => u (skipStore i)),
   (243,fun i => u (storeAt i)),
   (246,fun i => u (loadAt i)),
   (247,fun i => u (noTree i)),
   (324,fun i => u (noPost i)),
   (7,fun _ => u c),
   (2,fun i => u (i))]

def lastOut (c : ℕ) : Saved :=
  [(324,fun i => u (noPost i)),
   (7,fun _ => u c)]

def sqStart := pair 132 120 119
def sqEnd := pair 234 230 234

def sqTotalStart := pair 256 252 253
def sqTotalEnd := pair 318 248 249

def crossStart := pair 348 348 347
def crossEnd := pair 449 457 461

def crossTotalStart := pair 462 469 470
def crossTotalEnd := pair 524 465 466

def lastStart := pair 543 555 554
def lastEnd := pair 645 665 669

def lastTotalStart := pair 658 677 678
def lastTotalEnd := pair 720 673 674

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
