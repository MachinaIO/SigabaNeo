import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Product128
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffPack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Accumulator
import SigabaNeoStd.GPU.PTX.Block.Forward
import SigabaNeoStd.GPU.PTX.Block.Stride

/-! # Signed contributions to both decision kernels -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Warp PtxSym.Block.Straight

set_option maxRecDepth 24576
set_option maxHeartbeats 3500000


namespace Term

def Signed (y : ℤ) := -(2^127) ≤ y ∧ y < 2^127

theorem Signed.small {y : ℤ} (h : Signed y) : |y| < 2^128 := by
  unfold Signed at h
  rw [abs_lt]
  omega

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

end Term


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
