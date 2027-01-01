import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillTerm

/-!
# The first decision adds each signed plane at its own bit position
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.Term
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 64000
set_option maxHeartbeats 90000000

open PtxSym.Block.Straight
open Refill (sumReg)

def input (x : ℕ) (y : ℤ) (j : ℕ) : File ℕ :=
  [(166,lo y),(167,hi y),(40,j)] ++
    (List.range 11).map (fun k => (sumReg k,Fixed.word x k))

def output (x : ℕ) (y : ℤ) (s j : ℕ) : File ℕ :=
  (List.range 11).map (fun k => (sumReg k,Refill.Term.result x y (208-s+j*s) k))

def writes (r : Reg) : Bool := r == 17 || (19 ≤ r && r ≤ 28) || 40 < r

def checked (base width : ℕ) (x : ℕ) (y : ℤ) (s j : ℕ) :=
  Forward (program s base width).body 235 555 writes (input x y j) (output x y s j)

theorem all (base width : ℕ) (x : ℕ) (y : ℤ) (s j : ℕ) (hs : s ≤ 30) (hj : j < 3) :
    checked base width x y s j := by
  interval_cases s <;> interval_cases j <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.Term
