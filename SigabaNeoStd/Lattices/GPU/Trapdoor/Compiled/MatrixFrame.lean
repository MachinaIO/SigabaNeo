import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixJob
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Power

/-! # Register cuts for the four strided products in a coefficient tile -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

def xLane (a : Fin 256) := localX a
def yLane (a : Fin 256) := localY a

theorem x64 (a : Fin 256) : xLane a < 64 := Nat.mod_lt _ (by decide)
theorem y4 (a : Fin 256) : yLane a < 4 := by unfold yLane localY; omega

def coord (b : Plan) (t : b.Lanes) := b.coeff t.1 (xLane t.2)
def on (b : Plan) (t : b.Lanes) := bit (decide (xLane t.2 < b.extent t.1))

namespace Frame

variable (b : Plan) (d : Job) (t : b.Lanes)

/-- These are the built-in registers and the linear coefficient number. -/
def basic : Bindings :=
  [(0,b.z t.1),(1,b.x t.1),(2,64),(3,xLane t.2),(5,yLane t.2),(24,coord b t)]

def head : Bindings :=
  (27,b.poly t.1)::(6,0)::(7,262144)::(8,524288)::(9,786432)::(10,b.inner)::
  (11,b.cols)::(12,b.cols)::(13,b.rows)::(14,b.n)::(16,3407872)::(18,b.z t.1)::basic b t

def selected : Bindings :=
  (31,b.row t.1)::(36,b.col t.1)::(42,d.p)::basic b t

def prime : Bindings :=
  (57,Dot.batch d.p)::(62,b.muBase t.1)::selected b d t

def fields : Bindings :=
  (6,0)::(7,262144)::(8,524288)::(10,b.inner)::(11,b.cols)::(40,b.field t.1)::prime b d t

def gate := point 56
  ((39,on b t)::(40,b.field t.1)::(18,b.z t.1)::(16,3407872)::(6,0)::(7,262144)::
    (8,524288)::(10,b.inner)::(11,b.cols)::(57,Dot.batch d.p)::selected b d t)

def operands : Bindings :=
  (10,b.inner)::(11,b.cols)::(66,b.row t.1*b.inner%2^64)::
  (68,d.l.addr)::(69,d.l.row)::(70,d.l.col)::(72,d.l.inc*coord b t%2^64)::(73,d.l.w)::
  (75,b.cols)::(77,d.r.addr)::(78,d.r.row)::(79,d.r.col)::(81,d.r.inc*coord b t%2^64)::
  (82,d.r.w)::prime b d t

def strides : Bindings := (270,narrow b.inner)::(271,narrow b.cols)::operands b d t

def regs (i s w n : ℕ) : Bindings :=
  (268,i)::(269,n)::(63,s)::(64,w%2^64)::(65,w/2^64)::strides b d t

def run (i s w n : ℕ) := point 350 (regs b d t i s w n)
def flush (s w : ℕ) := point 593 ((63,s)::(64,w%2^64)::(65,w/2^64)::prime b d t)
def test (i s w n : ℕ) := if i < b.inner then run b d t i s w n else flush b d t s w
def sum (x : ℕ) := point 685 ((63,x)::selected b d t)

end Frame


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
