import SigabaNeoStd.Lattices.GPU.Runtime.Fields

namespace SigabaNeo.Lattices.GPU.Runtime.Reduction
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

/-! Signed input words. The PTX tests the sign before the unsigned
reduction, so the most negative 64-bit input needs no exceptional case. -/
open DoubleWord IntOp
local notation "B" => (2^64 : ℕ)

def sign (x : ℕ) := AluOp.apply (.setp .lt 64 true) [x,0]
def neg64 (x : ℕ) := AluOp.apply (.neg 64) [x]
def norm (x q : ℕ) := modWord x (q%B) (Barrett.reciprocal q/B)
def signed (x q : ℕ) := (Lachesis.toInt 64 x % (q:ℤ)).toNat

variable {x d i : ℕ}

theorem sign_eq (hx : x < B) : taken (sign x) = decide (2^63 ≤ x) := by
  change taken (bit (Cmp.lt.on 64 true x 0)) = _
  rw [taken_bit,Bool.eq_iff_iff]
  simp only [Cmp.on,ite_true,Cmp.test,decide_eq_true_eq,Lachesis.toInt,Nat.mod_eq_of_lt hx]
  split_ifs <;> omega

theorem norm_eq (hx : x < B) (hd : 0 < d) (lim : d ≤ B) : norm x d = x%d :=
  reduce_eq hx hd lim

theorem signed_pos (hx : x < B) (hd : 0 < d) (lim : d ≤ B) (hp : ¬2^63 ≤ x) :
    norm x d = signed x d := by
  rw [norm_eq hx hd lim,signed,Lachesis.toInt,Nat.mod_eq_of_lt hx,
    ite_eq_left (show x < 2^(64-1) by omega),← Int.natCast_emod,Int.toNat_natCast]

theorem neg64_eq (hx : x < B) (pos : 0 < x) : neg64 x = B-x := by
  change ofInt 64 (-(x:ℤ)) = _
  unfold ofInt;omega

theorem signed_neg (hx : x < B) (hd : 0 < d) (lim : d ≤ B) (hn : 2^63 ≤ x) :
    negWord (norm (neg64 x) d) (d%B) = signed x d := by
  have mag : B-x < B := by omega
  rw [neg64_eq hx (by omega),norm_eq mag hd lim,neg_eq (Nat.mod_lt _ hd) lim,
    signed,Lachesis.toInt,Nat.mod_eq_of_lt hx,ite_eq_right (show ¬x < 2^(64-1) by omega)]
  have r := Nat.mod_lt (B-x) hd
  rw [show (x:ℤ)-2^64 = 0-↑(B-x) by omega,← Int.sub_emod_emod,← Int.natCast_emod]
  rw [← Int.add_emod_right,show 0-(↑((B-x)%d):ℤ)+d = ↑(d-(B-x)%d) by omega,
    ← Int.natCast_emod,Int.toNat_natCast]

theorem signed_lt (hd : 0 < d) (x : ℕ) : signed x d < d := by
  have := Int.emod_lt_of_pos (Lachesis.toInt 64 x) (show (0:ℤ) < d by omega)
  unfold signed;omega

theorem zero64 (hx : x < B) :
    taken (AluOp.apply (.setp .eq 64 true) [x,0]) = decide (x=0) := by
  rw [eq64 hx (by decide),taken_bit]

/-- A compiler can add the negated divisor instead of subtracting it. -/
def remAdd (x d : ℕ) :=
  let r := residual x d (inverse d)
  plus (IntOp.choose 0 (neg64 d) (ltU 64 r d)) r

theorem remAdd_eq (hx : x < B) (hd : 0 < d) (lim : d < B) : remAdd x d = x%d := by
  have q : residual x d (inverse d) < B := by rw [residual_eq hx hd];omega
  rw [← mod_eq hx hd lim,remAdd,modWord,ltU_eq q lim,IntOp.choose_eq,IntOp.choose_eq,
    neg64_eq lim hd,plus_eq]
  split <;> rw [minus_eq _ _ (by unfold base;omega)] <;> unfold base <;> omega

end SigabaNeo.Lattices.GPU.Runtime.Reduction

namespace SigabaNeo.Lattices.GPU.Runtime.Regs
open PtxSym.Block.Scalar DoubleWord
local notation "B" => (2^64 : ℕ)

theorem product {s : Shape} (h : s.Valid) :
    low (low s.cols s.rows) (low s.degree s.limbs) = s.count := by
  simp only [low_eq,Nat.mod_mul_mod,Nat.mul_mod_mod]
  rw [Nat.mul_comm s.cols]
  exact Nat.mod_eq_of_lt (h.bound.trans (by decide : 2^62 < B))

theorem stride {s : Shape} (h : s.Valid) : low s.degree s.limbs = s.stride :=
  (low_eq ..).trans (Nat.mod_eq_of_lt h.small.2.2.2.2.1)

def tailAddr (param limbs : ℕ) := plus (plus param (low limbs 24)) 72

theorem tailAddr_eq (param limbs j : ℕ) :
    offset (tailAddr param limbs) (8*j) = argAddr param limbs j := by
  simp only [argAddr,tailAddr,offset_eq,plus_eq,base,Nat.mod_add_mod,Nat.add_assoc]

end SigabaNeo.Lattices.GPU.Runtime.Regs
