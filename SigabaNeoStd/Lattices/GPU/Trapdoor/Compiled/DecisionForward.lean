import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionTerm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionFirst
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillDefs

/-! # Runtime scale and plane offsets in the signed accumulator -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Warp PtxSym.Block.Straight

set_option maxRecDepth 64000
set_option maxHeartbeats 112000000


namespace Term

def bank (r x : ℕ) : File ℕ :=
  (List.range 11).map (fun k => (r-k,Fixed.word x k))

def words (r x : ℕ) (y : ℤ) (s : ℕ) : File ℕ :=
  (List.range 11).map (fun k => (r-k,result x y s k))

def firstWrites (r : Reg) := (60 ≤ r && r ≤ 70) || r == 89 || 292 < r
def refillWrites (r : Reg) := (14 ≤ r && r ≤ 24) || r == 62 || 264 < r

def first (x : ℕ) (y : ℤ) (s j : ℕ) :=
  Forward decision_first_kernel.body 289 598 firstWrites
    ((218,lo y)::(219,hi y)::(71,j)::(293,s)::bank 70 x)
    (words 70 x y (208-s+j*s))

def refill (x : ℕ) (y : ℤ) (j : ℕ) :=
  Forward decision_refill_kernel.body 271 578 refillWrites
    ((190,lo y)::(191,hi y)::(45,j)::bank 24 x)
    (words 24 x y (24*j))

theorem allRefill (x : ℕ) (y : ℤ) (j : ℕ) (hj : j < 11) :
    refill x y j := by
  interval_cases j <;> exact kept% 11

theorem allFirst (x : ℕ) (y : ℤ) (s j : ℕ) (hs : s ≤ 37) (hj : j < 3) :
    first x y s j := by
  interval_cases j <;> interval_cases s <;> exact kept% 11

end Term


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
