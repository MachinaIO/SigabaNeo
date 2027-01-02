import SigabaNeoStd.Lattices.GPU.Runtime.WideDivision

namespace SigabaNeo.Lattices.GPU.Runtime.Wide
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4100000

/-! Return the single-word quotient and remainder. The high word of
the residual participates in the comparison even though the corrected
remainder always fits in one word. -/
open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)
variable {x y p : ℕ}

def large (r : Pair) (p : ℕ) :=
  either (AluOp.apply (.setp .ne 64 true) [r.2,0]) (geU 64 r.1 p)

def correctPair (q r : Pair) (p : ℕ) : Pair :=
  let c := large r p
  (plus (IntOp.choose 1 0 c) q.1,minus r.1 (IntOp.choose p 0 c))

def divide (u : Pair) (p : ℕ) :=
  let q := estimate u (mu p)
  correctPair q (diff u (timesWord q p)) p

theorem large_eq (hx : x < D) (hp : p < B) :
    large (limbs x) p = bit (decide (p ≤ x)) := by
  rw [large,ne64 (hi_lt hx) (by decide),geU_eq (lo_lt x) hp,either_eq]
  apply congrArg bit
  rw [Bool.eq_iff_iff,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  simp only [limbs,base];omega

theorem correctPair_eq (hx : x < D) (pos : 0 < p) (lim : p < B) (fit : x/p < B) :
    correctPair (limbs (Barrett.quotient x p)) (limbs (x-Barrett.quotient x p*p)) p =
      (x/p,x%p) := by
  let q := Barrett.quotient x p
  let r := x-q*p
  have r_lt : r < D := (Nat.sub_le ..).trans_lt hx
  obtain ⟨quo,rem⟩ := correctionStep hx pos
  change q+(decide (p ≤ r)).toNat = x/p at quo
  change (if decide (p ≤ r) then r-p else r) = x%p at rem
  have small := (Nat.mod_lt x pos).trans lim
  rw [correctPair,large_eq r_lt lim,choose_eq,choose_eq]
  change (plus (if decide (p ≤ r) then 1 else 0) (q%B),
    minus (r%B) (if decide (p ≤ r) then p else 0)) = _
  rw [plus_eq,base,Nat.add_mod_mod]
  by_cases ge : p ≤ r
  · simp only [decide_eq_true ge,ite_true,Bool.toNat_true] at quo rem ⊢
    rw [minus_eq _ _ (by unfold base;omega)]
    unfold base;exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  · simp only [decide_eq_false ge,Bool.false_eq_true,ite_false,Bool.toNat_false] at quo rem ⊢
    rw [minus_eq _ _ (Nat.zero_le _)]
    unfold base;exact Prod.ext (by dsimp;omega) (by dsimp;omega)

theorem divide_eq (hx : x < D) (pos : 0 < p) (lim : p < B) (fit : x/p < B) :
    divide (limbs x) p = (x/p,x%p) := by
  have a := (Barrett.bounds hx pos).1
  rw [divide,estimated hx,timesWord_eq lim (a.trans_lt hx),DoubleWord.diff_eq hx a,
    correctPair_eq hx pos lim fit]

def extendedEstimate (x y : ℕ) (w : Pair) :=
  let a := bump (DoubleWord.mul w.2 x) (DoubleWord.high x w.1)
  let b := addWord a.2 (timesWord (y,0) w.2)
  let c := addWord a.1 (timesWord (y,0) w.1)
  addWord b.1 (c.2,b.2)
def extendedDivide (x y p : ℕ) :=
  let q := extendedEstimate x y (mu p)
  correctPair q (diff (x,y) (timesWord q p)) p

theorem extended_eq (hx : x < B) (y p : ℕ) : extendedDivide x y p = divide (x,y) p := by
  have e (z : ℕ) : timesWord (y,0) z = DoubleWord.mul y z := by
    rw [timesWord,show low 0 z = low y 0 by simp [low_eq],trim];rfl
  have lim : (mu p).2 < B := hi_lt (Reciprocal.reciprocal_lt p)
  have comm : DoubleWord.mul (mu p).2 x = DoubleWord.mul x (mu p).2 := by
    rw [mul_eq lim hx,mul_eq hx lim,mul_comm]
  simp only [extendedDivide,extendedEstimate,e,comm]
  rfl

end SigabaNeo.Lattices.GPU.Runtime.Wide
