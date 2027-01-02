import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTrial
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetShuffle
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterDenominator
import SigabaNeoStd.GPU.PTX.Block.Retain
import SigabaNeoStd.GPU.PTX.Block.TripleWordOps

/-! # Registers live across a position, a ballot and a cutoff -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 32768
set_option maxHeartbeats 5200000


def octet (k : ℕ) : Fin 4 := ⟨k%4,Nat.mod_lt _ (by decide)⟩
def position (k : ℕ) := (octet k).val*8
def mask (k : ℕ) := 255*2^(position k)

theorem position_le (k : ℕ) : position k+8 ≤ 32 := by unfold position;omega

theorem mask_lt (k : ℕ) : mask k < 2^32 := by
  rw [mask,← Winner.mask_eq]
  exact Winner.mask_lt (position_le k)

namespace Plan
variable (p : Plan) (k i : ℕ)

def outputRegs : Bindings :=
  [(8,p.idx),(17,p.addr.work p.s),(25,262148),(27,p.s.n),(46,p.dest k),(0,64),(1,k/8),
    (2,k%8*8+i)]

def constantRegs : Bindings :=
  [(4,p.prime),(7,p.md.mu%2^64),(9,p.length),(11,p.s.liftHalf p.md),(19,p.md.mu/2^64),
    (30,p.addr.coins),(47,p.limit),(50,p.start k),(52,0),(53,1),(63,p.digits),(194,p.s.base),
    (241,0),(250,p.s.digitHalf),(256,p.radius),(257,(2^64-p.radius)%2^64),(259,i),
    (260,position k),(262,mask k),(263,Double.PTX.cvt 64 p.s.g),(264,8*p.s.n),(265,p.s.g/2),
    (270,0)] ++ p.outputRegs k i

def returnPoint (bad failed : ℕ) := point 71 ((52,bad)::(53,failed)::p.outputRegs k i)

def rootPoint (x : ℕ) :=
  point 3493 ([(189,x%2^64),(192,x/2^64),(52,0),(53,1)] ++ p.outputRegs k i)

end Plan

namespace Stage
variable {p : Plan} (a : Stage p) (i : ℕ)

def cycleRegs : Bindings :=
  [(10,a.weight),(12,a.norm%2^64),(13,a.norm/2^64),(189,a.height%2^64),(192,a.height/2^64),
    (255,a.scale),(269,a.v),(271,a.i)] ++ p.constantRegs a.row i

def enter (pos : ℕ) := point 304 ((272,pos)::a.cycleRegs i)

def prevRegs : Bindings :=
  [(276,a.prev%2^64),(280,a.prev/2^64),(308,bit (decide (a.i ≤ p.extras)))] ++ a.cycleRegs i

def centerRegs : Bindings :=
  [(309,a.divisor/2^64),(310,a.divisor%2^64),(313,a.half)] ++ a.prevRegs i

def sampled : Option Digit → Thread
  | none => point 3247 ([(334,0),(335,0)] ++ a.prevRegs i)
  | some z => point 3247 ([(334,z.value),(335,1),(272,z.pos)] ++ a.prevRegs i)

end Stage

namespace Draw
variable {p : Plan} (a : Draw p) (pos i : ℕ)

def roundedRegs : Bindings :=
  [(349,a.floor),(395,a.rem%2^64),(399,a.rem/2^64)] ++ a.state.centerRegs i

def controls : Bindings :=
  [(461,Candidate.flag a.state.half),(463,a.pace),(466,bit (decide (a.state.i < p.extras))),
    (468,Candidate.mask a.state.half)] ++ a.roundedRegs i

def saved : Bindings :=
  [(493,(Double.PTX.denominator a.state.left a.state.right).1),
    (483,(Double.PTX.denominator a.state.left a.state.right).2)] ++ a.controls i

def loopRegs : Bindings := (272,pos)::a.saved i
def start := point 579 (a.loopRegs pos i)

def words (x y : ℕ) := point 602 ([(501,x),(500,y)] ++ a.loopRegs pos i)

def candidateRegs : Bindings :=
  let o := a.offer pos i
  [(520,o.value),(519,o.b),(518,o.top.val)] ++ a.loopRegs pos i

def candidate := point 626 (a.candidateRegs pos i)

def distanceWords : Bindings :=
  let r := a.distance pos i
  [(547,r%2^128%2^64),(551,r%2^128/2^64),(563,r/2^128)]

def prepared : Bindings := a.distanceWords pos i ++ a.candidateRegs pos i

def comparePoint := point 702 (a.prepared pos i)

def flag := Screen.code (a.quick pos i)
def flags : Bindings := (614,a.flag pos i)::a.prepared pos i
def compared := point 816 (a.flags pos i)
def voting := point 817 ((698,(a.vote pos i).toNat)::a.flags pos i)

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
