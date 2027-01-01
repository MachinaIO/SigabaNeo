import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillTree
import SigabaNeoStd.GPU.PTX.Block.Forward

/-!
# Signed shifted accumulation in the decision_refill leader
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 64000
set_option maxHeartbeats 18000000

open PtxSym.Block.Warp

open PtxSym.Block.Straight

namespace Term
def mask (y : ℤ) := (AluOp.shr 64 true).apply [hi y,63]
def wide (v : ℕ) := (AluOp.cvt 128 64 false).apply [v]
def bottom (y : ℤ) := (AluOp.add 128).apply [wide (lo y),wide (mask y)]
def carryOut (y : ℤ) := (AluOp.setp .ge 128 false).apply [bottom y,2^64]
def top (y : ℤ) := (AluOp.add 128).apply
  [wide (hi y),(AluOp.add 128).apply [wide (mask y),carryOut y]]
def magnitude (y : ℤ) (v : ℕ) := (AluOp.xor 64).apply [(AluOp.cvt 64 128 false).apply [v],mask y]
def narrow (v : ℕ) := (AluOp.cvt 32 64 false).apply [v]
def right (v k : ℕ) := (AluOp.shr 64 false).apply [v,k]
def left (v k : ℕ) := (AluOp.shl 64).apply [v,k]

def joined (a b k : ℕ) :=
  if 64 ≤ k then right b (k-64)
  else (AluOp.or 64).apply [right a k,left b (64-k)]

def slice (a b s n : ℕ) : ℕ :=
  if s+128 ≤ n ∨ n+32 ≤ s then 0
  else if n < s then (AluOp.shl 32).apply [narrow a,s-n]
  else narrow (joined a b (n-s))

def fold (y : ℤ) (s i : ℕ) :=
  (AluOp.xor 32).apply
    [slice (magnitude y (bottom y)) (magnitude y (top y)) s (32*i),narrow (mask y)]

def extend (v : ℕ) := (AluOp.cvt 64 32 false).apply [v]
def plus (x y : ℕ) := (AluOp.add 64).apply [x,y]

def step (x : ℕ) (y : ℤ) (s i c : ℕ) :=
  plus (plus c (extend (Fixed.word x i))) (extend (fold y s i))

def subtotal (x : ℕ) (y : ℤ) (s : ℕ) : ℕ → ℕ
  | 0 => step x y s 0 (right (hi y) 63)
  | i+1 => step x y s (i+1) (right (subtotal x y s i) 32)

def result (x : ℕ) (y : ℤ) (s i : ℕ) :=
  if i = 10 then (AluOp.add 32).apply [fold y s 10,
    (AluOp.add 32).apply [Fixed.word x 10,narrow (right (subtotal x y s 9) 32)]]
  else narrow (subtotal x y s i)

def input (σ : Shape) (x : ℕ) (y : ℤ) (j : ℕ) : File ℕ :=
  [(σ.reg 159,lo y),(σ.reg 160,hi y),(11,j)] ++
    (List.range 11).map (fun k => (22-k,Fixed.word x k))

def output (x : ℕ) (y : ℤ) (j : ℕ) : File ℕ :=
  (List.range 11).map (fun k => (22-k,result x y (24*j) k))

def writes (r : Reg) : Bool := (12 ≤ r && r ≤ 22) || 31 < r

def checked (σ : Shape) (base width : ℕ) (x : ℕ) (y : ℤ) (j : ℕ) :=
  Forward (σ.kernel base width).body (σ.pc 233) (σ.pc 521) writes (input σ x y j) (output x y j)

theorem all (σ : Shape) (base width : ℕ) (x : ℕ) (y : ℤ) (j : ℕ) (hj : j < 11) :
    checked σ base width x y j := by
  cases σ <;> interval_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Term


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
