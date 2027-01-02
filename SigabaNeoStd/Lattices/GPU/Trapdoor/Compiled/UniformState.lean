import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformScan
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Linear
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeUniform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Region

/-! # Registers shared by the two sections of the key sampler -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32768

structure Args where
  s : Shape
  m : Modulus
  tower : ℕ
  key : ℕ
  coins : ℕ
  temp : ℕ

namespace Args

variable (q : Args)

def count := q.s.m*q.s.cells

def descriptor : Launch KeyOp :=
  Launch.linear .uniform q.count [q.s.packed,q.s.tower q.tower q.m,q.key,q.coins,q.temp]

abbrev call (heap : List Alloc) := q.descriptor.native heap

abbrev prog (heap : List Alloc) : Machine (Linear.Threads q.count) :=
  (q.call heap).prog uniform_kernel

def status := Word.target 6 q.s.keyStatus 4 (.inl rfl)
def publicIndex (i : ℕ) := pubIndex q.s q.tower i
def publicStart (i : ℕ) := q.publicIndex i*q.s.sampling.publicTrials

structure Valid : Prop where
  shape : q.s.Valid
  modulus : q.m.Valid q.s.n
  digits : q.s.length q.m ≤ q.s.digits
  tower : q.tower < q.s.count

/-- Live values at the start of the second section. -/
def saved (i : ℕ) : Bindings :=
  [(8,q.tower),(10,q.m.p),(12,q.key),(14,q.temp),(15,q.coins),(33,i),(34,262264),
    (35,q.s.m),(36,q.s.sampling.radius),(37,q.s.sampling.publicTrials),
    (38,q.s.sampling.secretTrials),(41,q.s.n*q.s.m)]

def secretSaved (i : ℕ) : Bindings :=
  [(10,q.m.p),(12,q.key),(14,q.temp),(33,i),(34,262264),(36,q.s.sampling.radius)]

def resume (i : ℕ) := point 119 (q.saved i)

def center (i v : ℕ) := point 213 ((144,v)::q.secretSaved i)

def convert (i v : ℕ) := point 244 [(144,v),(10,q.m.p),(14,q.temp),(33,i)]

end Args
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
