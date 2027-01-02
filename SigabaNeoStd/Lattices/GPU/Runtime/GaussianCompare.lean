import SigabaNeoStd.Lattices.GPU.Runtime.GaussianRead
import SigabaNeoStd.Lattices.GPU.Runtime.WideCompare

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5600000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp

def xorWord (x y : ℕ) := AluOp.apply (.xor 64) [x,y]
def same (u v : Pair) :=
  AluOp.apply (.setp .eq 64 true) [join (xorWord u.1 v.1) (xorWord u.2 v.2),0]

theorem xor_zero (hx : x < B) (hy : y < B) : xorWord x y = 0 ↔ x = y := by
  change (x ^^^ y)%B = 0 ↔ _
  rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy)]
  constructor
  · intro e
    have f := congrArg (· ^^^ y) e
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using f
  · intro e;rw [e,Nat.xor_self]

theorem zeroJoin (hx : x < B) (hy : y < B) :
    AluOp.apply (.setp .eq 64 true) [join x y,0] = bit (decide (x=0 ∧ y=0)) := by
  have e : join x y = x ||| y := Nat.mod_eq_of_lt (Nat.or_lt_two_pow hx hy)
  rw [e,eq64 (Nat.or_lt_two_pow hx hy) (by decide)]
  simp only [Nat.or_eq_zero_iff]

theorem pair_same (hx : x < D) (hy : y < D) :
    same (limbs x) (limbs y) = bit (decide (x=y)) := by
  have lt (a b : ℕ) : xorWord a b < B := Nat.mod_lt _ (by decide)
  rw [same,zeroJoin (lt ..) (lt ..)]
  simp only [xor_zero (lo_lt x) (lo_lt y),xor_zero (hi_lt hx) (hi_lt hy)]
  apply congrArg bit
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  unfold limbs base;dsimp only;omega

theorem pair_zero (hx : x < D) :
    AluOp.apply (.setp .eq 64 true) [join (limbs x).1 (limbs x).2,0] = bit (decide (x=0)) := by
  rw [zeroJoin (lo_lt x) (hi_lt hx)]
  apply congrArg bit
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  unfold limbs base;dsimp only;omega

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
