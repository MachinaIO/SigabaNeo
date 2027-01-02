import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCompare
import SigabaNeoStd.Lattices.GPU.Runtime.WideDivision

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4800000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

/-! Correcting a two-word estimate with a two-word divisor. No narrowing
of the quotient, divisor, or residual to a single residue limb is needed. -/
open IntOp

def pairMul (u v : Pair) : Pair :=
  (low u.1 v.1,plus (plus (DoubleWord.high u.1 v.1) (low u.1 v.2)) (low u.2 v.1))

theorem pairMul_eq (l : x*y < D) :
    pairMul (limbs x) (limbs y) = limbs (x*y) := by
  have repr : x*y = x%B*(y%B) + B*(x%B*(y/B)+x/B*(y%B)+B*(x/B)*(y/B)) := by
    calc
      _ = (B*(x/B)+x%B)*(B*(y/B)+y%B) := by rw [Nat.div_add_mod,Nat.div_add_mod]
      _ = _ := by ring
  have hi := hi_lt l
  rw [pairMul,DoubleWord.high_eq (lo_lt x) (lo_lt y)]
  simp only [limbs,base,low_eq,plus_eq,Nat.mod_add_mod,Nat.add_mod_mod,Prod.mk.injEq] at hi ⊢
  rw [repr,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide)]
  rw [repr,Nat.add_mul_div_left _ _ (by decide)] at hi
  rw [Nat.mul_assoc B (x/B) (y/B)] at hi ⊢
  omega

def corrDiff (u p : Pair) : Pair :=
  let f := asPred (pairTest .ge u p)
  diff u (IntOp.choose p.1 0 f,IntOp.choose p.2 0 f)

theorem corrDiff_eq (l : x < D) (b : y < D) :
    corrDiff (limbs x) (limbs y) = limbs (if decide (y ≤ x) then x-y else x) := by
  rw [corrDiff,pair_ge l b,pred_mask,choose_eq,choose_eq]
  split
  · exact DoubleWord.diff_eq l (of_decide_eq_true ‹_›)
  · exact DoubleWord.diff_eq (y:=0) l (Nat.zero_le _)

theorem estimatedDiff (l : x < D) (b : 0 < y) :
    diff (limbs x) (pairMul (limbs (Barrett.quotient x y)) (limbs y)) =
      limbs (x-Barrett.quotient x y*y) := by
  have u := (Barrett.bounds l b).1
  rw [pairMul_eq (u.trans_lt l),DoubleWord.diff_eq l u]

theorem quotient_eq (l : x < D) (b : 0 < y) (lim : y < D) :
    let q := Barrett.quotient x y
    let rem := limbs (x-q*y)
    Wide.bump (limbs q) (asWord (pairTest .ge rem (limbs y))) = limbs (x/y) ∧
    corrDiff rem (limbs y) = limbs (x%y) := by
  let q := Barrett.quotient x y
  let r := x-q*y
  have small : r < D := (Nat.sub_le ..).trans_lt l
  have step := Wide.correctionStep l b
  have bound : q+(decide (y ≤ r)).toNat < D :=
    step.1.trans_lt ((Nat.div_le_self x y).trans_lt l)
  dsimp only
  rw [pair_ge small lim,word_mask,Wide.bump_eq,addWord_eq (bool_lt _) (by omega : q < D) bound,
    corrDiff_eq small lim,step.1,step.2]
  exact ⟨rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
