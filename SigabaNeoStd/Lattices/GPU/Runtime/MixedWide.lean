import SigabaNeoStd.Lattices.GPU.Runtime.WideDivision
import SigabaNeoStd.Lattices.GPU.Runtime.MixedRound
import SigabaNeoStd.GPU.PTX.Block.DoubleWordSum

namespace SigabaNeo.Lattices.GPU.Runtime.Mixed
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

/-! In mixed-radix arithmetic a modulus word of zero encodes 2^64.
All multiply-adds below fit two words, even at that radix. -/
open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)
variable {p x y z q r : ℕ}

def radix (q : ℕ) : Pair :=
  let f := AluOp.apply (.setp .eq 64 true) [q,0]
  (IntOp.choose 0 q f,IntOp.choose 1 0 f)

theorem radix_eq (hp : 0 < p) (lim : p ≤ B) : radix (p%B) = limbs p := by
  rcases lim.eq_or_lt with rfl|lt
  · rfl
  rw [radix,Nat.mod_eq_of_lt lt,eq64 lt (by decide),choose_eq,choose_eq,
    decide_eq_false hp.ne',limbs,base,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt]
  rfl

theorem fits (lim : p ≤ B) (hx : x < B) (hy : y < B) : p*x+y < D := by
  have u := Nat.mul_le_mul lim (show x ≤ B-1 by omega)
  omega

def mac (q x y : ℕ) := Wide.bump (timesWord (radix q) x) y

theorem mac_eq (hp : 0 < p) (lim : p ≤ B) (hx : x < B) (hy : y < B) :
    mac (p%B) x y = limbs (p*x+y) := by
  have f := fits lim hx hy
  rw [mac,radix_eq hp lim,timesWord_eq hx (by unfold base;omega),Wide.bump_eq,
    addWord_eq hy (by unfold base;omega) f]

theorem horner (hq : 0 < q) (pq : q ≤ B) (hp : 0 < p) (lim : p ≤ B)
    (hx : x < B) (hy : y < B) : Wide.reduce (mac (p%B) x y) q = (p*x+y)%q := by
  rw [mac_eq hp lim hx hy,Wide.reduce_eq (fits lim hx hy) hq pq]

def twice (x : ℕ) : Pair := (scaled x 1,shr x 63)

theorem twice_eq (hx : x < B) : twice x = limbs (2*x) := by
  rw [twice,scaled_eq (by decide),pow_one,mul_comm,shr_eq hx (by decide),limbs]
  exact Prod.ext rfl (by dsimp only [base];omega)

def flag (q x c : ℕ) := asWord (pairTest .ge (Wide.bump (twice x) c) (radix q))

theorem flag_eq (hp : 0 < p) (lim : p ≤ B) (hx : x < B) (b : Bool) :
    flag (p%B) x b.toNat = (Mixed.carry p x b).toNat := by
  have h := bool_lt b
  rw [flag,twice_eq hx,radix_eq hp lim,Wide.bump_eq,addWord_eq h (by unfold base;omega)
    (by unfold base;omega),pair_ge (by omega) (by omega),word_mask]
  rfl

theorem strict (hp : 0 < p) (lim : p ≤ B) (hx : x < B) :
    asPred (pairTest .gt (twice x) (radix (p%B))) = bit (decide (p < 2*x)) := by
  rw [twice_eq hx,radix_eq hp lim,pair_gt (by omega) (by omega),pred_mask]

def revSub (x y q : ℕ) :=
  plus (minus x y) (IntOp.choose q 0 (ltU 64 x y))

theorem revSub_eq (hx : x < p) (hy : y < p) (lim : p ≤ B) :
    revSub x y (p%B) = (x+p-y)%p := by
  rw [← Reduction.sub_eq hx hy lim,revSub,subWord,plus_eq,plus_eq,add_comm]

theorem product_plus (hx : x < B) (hy : y < B) (hz : z < B) (hr : r < B) :
    sum (Wide.bump (z,0) r) (DoubleWord.mul x y) = limbs (x*y+z+r) := by
  have size : x*y+z+r < D := by
    have := Nat.mul_le_mul (show x ≤ B-1 by omega) (show y ≤ B-1 by omega)
    omega
  have e : (z,0) = limbs z := Prod.ext (Nat.mod_eq_of_lt hz).symm (Nat.div_eq_of_lt hz).symm
  rw [e,Wide.bump_eq,addWord_eq hr (by unfold base;omega) (by unfold base;omega),
    mul_eq hx hy,DoubleWord.sum_eq (by unfold base;omega) (prod_lt hx hy),
    show z+r+x*y = x*y+z+r by omega,Nat.mod_eq_of_lt size]


end SigabaNeo.Lattices.GPU.Runtime.Mixed
