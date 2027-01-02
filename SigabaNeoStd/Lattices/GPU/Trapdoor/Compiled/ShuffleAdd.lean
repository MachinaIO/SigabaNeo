import SigabaNeoStd.GPU.PTX.Block.WarpProgram
import SigabaNeoStd.Lattices.GPU.Trapdoor.Reduction

/-!
# One shuffle and carry round on a pair of 64-bit registers

The only assumption about the source is that all 32 lanes participate.
The formulas below also apply to lanes with discarded results.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

def lo (a : ℤ) := (a % 2^64).toNat
def hi (a : ℤ) := (a / 2^64 % 2^64).toNat

def lower (x : ℕ → ℤ) : Value := fun i => lo (x i)
def upper (x : ℕ → ℤ) : Value := fun i => hi (x i)
def const (n : ℕ) : Value := fun _ => n

def move (d : ℕ) (x : Value) : Value :=
  compute (.pack 32) [
    shuffled .down (piece x 0 32) (const d) (const 31),
    shuffled .down (piece x 32 32) (const d) (const 31)]

def widen (x : Value) := compute (.cvt 128 64 false) [x]
def narrow (x : Value) := compute (.cvt 64 128 false) [x]
def plus (x y : Value) := compute (.add 128) [x,y]
def carry (x : Value) := compute (.setp .ge 128 false) [x,const (2^64)]

def lowSum (d : ℕ) (x : ℕ → ℤ) :=
  plus (widen (move d (lower x))) (widen (lower x))

def highSum (d : ℕ) (x : ℕ → ℤ) :=
  plus (widen (move d (upper x))) (plus (widen (upper x)) (carry (lowSum d x)))

theorem move_eq (d : ℕ) (x : Value) (k : Fin 32) :
    move d x k = x ⟨(shflSrc .down k d 31).1, by
      rw [Reduction.source]; split <;> omega⟩ % 2^64 := by
  let j := (shflSrc .down k d 31).1
  have hj : j < 32 := by unfold j; rw [Reduction.source]; split <;> omega
  let v := x ⟨j%32,Nat.mod_lt _ (by decide)⟩
  change cat 32 (bits v 32 32 % 2^32) (bits v 0 32 % 2^32) = _
  have h : v = x ⟨j,hj⟩ := congrArg x (Fin.ext (Nat.mod_eq_of_lt hj))
  rw [h]
  dsimp only [j,cat,bits,pow_zero,Nat.div_one,Nat.mod_mod]
  omega

theorem transfer_mod (y : ℤ) : Reduction.transfer y % 2^128 = y % 2^128 := by
  change _ % ((2^128 : ℕ) : ℤ) = _
  rw [Reduction.transfer,Int.bmod_emod]
  omega

theorem lowSum_eq (d : ℕ) (x : ℕ → ℤ) (k : Fin 32) :
    lowSum d x k = lo (x (shflSrc .down k d 31).1) + lo (x k) := by
  change ((move d (lower x) k % 2^64 % 2^128) + (lower x k % 2^64 % 2^128)) % 2^128 = _
  rw [move_eq]
  dsimp only [lower,lo]
  omega

theorem lower_eq (d : ℕ) (x : ℕ → ℤ) :
    narrow (lowSum d x) = lower (Reduction.next d x) := by
  funext k
  change lowSum d x k % 2^128 % 2^64 = _
  rw [lowSum_eq]
  have h := transfer_mod (x (shflSrc .down k d 31).1)
  unfold lower lo Reduction.next
  omega

theorem short_eq (d : ℕ) (x : ℕ → ℤ) :
    compute (.add 64) [move d (lower x),lower x] = lower (Reduction.next d x) := by
  rw [← lower_eq]
  funext k
  change (move d (lower x) k + lower x k) % 2^64 = lowSum d x k % 2^128 % 2^64
  rw [lowSum_eq,move_eq]
  dsimp only [lower,lo]
  omega

theorem carry_eq (d : ℕ) (x : ℕ → ℤ) (k : Fin 32) :
    carry (lowSum d x) k = if 2^64 ≤ lo (x (shflSrc .down k d 31).1) + lo (x k) then 1 else 0 := by
  change (if Cmp.on .ge 128 false (lowSum d x k) (2^64) then 1 else 0) = _
  rw [lowSum_eq]
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  unfold lo
  split <;> split <;> omega

theorem upper_eq (d : ℕ) (x : ℕ → ℤ) :
    narrow (highSum d x) = upper (Reduction.next d x) := by
  funext k
  change ((move d (upper x) k % 2^64 % 2^128 +
    (upper x k % 2^64 % 2^128 + carry (lowSum d x) k) % 2^128) % 2^128) % 2^128 % 2^64 = _
  rw [move_eq,carry_eq]
  have h := transfer_mod (x (shflSrc .down k d 31).1)
  split <;> dsimp only [upper,hi,lo,Reduction.next] at * <;> omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
