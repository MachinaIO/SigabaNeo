import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpReuse
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpRead

/-!
# Live registers for the three consecutive reductions
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp
open Refill (Saved)

/-- Positions of the two components after the signed CRT recovery.
All live registers are indexed by thread within this block. -/
abbrev Values := ℕ → ℤ

def operands (a b : Values) (block : ℕ) : Saved :=
  [(1,fun _ => u block),(2,u),(34,fun i => u (lo (a i))),(56,fun i => u (lo (b i)))]

def firstFrame (f : Form) (a b : Values) (block : ℕ) : Saved :=
  (8,u) :: (operands a b block ++ match f with
    | .regular => []
    | .eight => [(62,fun _ => 8)]
    | .sixteen => [(62,fun _ => 16)])

def leaderFrame : Saved :=
  [(193,valueTest),(197,fun i => low32 (1024 + low32 (shrw 32 (u i) 1 &&& 2147483632)))]

def afterStore (a b : Values) (block : ℕ) : Saved :=
  (196,fun _ => 1024)::(leaderFrame ++ operands a b block)

def selectFrame : Saved :=
  [(201,fun i => gt i 31),(200,fun i => low32 (1024 + shl32 (u i) 4))] ++ leaderFrame

def gatherFrame (a b : Values) (block : ℕ) : Saved :=
  selectFrame ++ operands a b block

def later (b : Values) (p : UInt64) : Saved :=
  [(284,fun i => if i = 0 then 0 else 1),(283,fun _ => p),(285,fun _ => 1),
   (2,u),(56,fun i => u (lo (b i)))] ++ selectFrame

def firstInput : Form → Stage
  | .regular => pair 75 74 73
  | _ => pair 76 75 74

def firstSum := pair 177 184 188
def firstLoad := pair 199 206 207
def firstResult := pair 261 202 203

def crossInput := pair 279 291 290
def crossSum := pair 380 400 404
def crossLoad := pair 393 412 413
def crossResult := pair 455 408 409

def highInput := pair 460 484 483
def highSum := pair 562 594 598
def highLoad := pair 575 606 607
def highResult := pair 637 602 603

theorem firstInput_saved (f : Form) : (firstInput f).saved = [] := by cases f <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
