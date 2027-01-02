import SigabaNeoStd.GPU.PTX.Block.DoubleWord
import SigabaNeoStd.Lattices.GPU.Barrett

/-! # Reduction of two PTX registers with a runtime reciprocal

This is the instruction sequence shared by the roots, public row and
matrix multiplication kernels. All comparisons and borrows use the same
widths as the decoded sequence, including its last 65-bit comparison. -/

namespace SigabaNeo.Lattices.GPU.Reciprocal

open PtxSym.Block.Scalar.DoubleWord Lachesis

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

local notation "B" => base

def estimate (x mu : Pair) :=
  let a := addWord (high x.1 mu.1) (mul x.1 mu.2)
  let b := addWord a.2 (mul x.2 mu.2)
  let c := addWord a.1 (mul x.2 mu.1)
  addWord b.1 (c.2,b.2)

def correct (r : Pair) (p : ℕ) :=
  let lt := AluOp.apply (.setp .lt 64 false) [r.1,p]
  let isZero := AluOp.apply (.setp .eq 64 true) [r.2,0]
  let small := AluOp.apply (.and 1) [isZero,lt]
  minus r.1 (AluOp.apply .selp [0,p,small])

def reduce (x mu : Pair) (p : ℕ) :=
  correct (diff x (timesWord (estimate x mu) p)) p

def multiply (mu : Pair) (p a b : ℕ) := reduce (mul a b) mu p
def squared (mu : Pair) (p a : ℕ) := reduce (square a) mu p

variable {x y p : ℕ}

theorem reciprocal_lt (p : ℕ) : Barrett.reciprocal p < B*B :=
  (Nat.div_le_self _ _).trans_lt (by decide)

private theorem stitch (hy : y < B*B) (hs : x+y/B < B*B) :
    addWord (limbs x).1 ((limbs y).2,(limbs x).2) = limbs (x+y/B) := by
  let v := y/B+B*(x/B)
  have e : v+x%B = x+y/B := by unfold v base; omega
  have pair : ((limbs y).2,(limbs x).2) = limbs v := by
    have h : y/B < B := hi_lt hy
    exact Prod.ext (by unfold limbs v base at *; dsimp; omega)
      (by unfold limbs v base at *; dsimp; omega)
  have h : v+(limbs x).1 < B*B := by rw [show (limbs x).1 = x%B from rfl,e]; exact hs
  rw [pair,addWord_eq (lo_lt _) ((Nat.le_add_right ..).trans_lt h) h]
  exact congrArg limbs e

theorem estimate_eq (hx : x < B*B) (hy : y < B*B) :
    estimate (limbs x) (limbs y) = limbs (Barrett.estimate x y) := by
  let a := (x%B)*(y/B)+(x%B)*(y%B)/B
  let b := (x/B)*(y/B)+a/B
  let c := (x/B)*(y%B)+a%B
  have xl : x%B < B := lo_lt x
  have xh : x/B < B := hi_lt hx
  have yl : y%B < B := lo_lt y
  have yh : y/B < B := hi_lt hy
  have f : x%B*(y%B)/B < B := hi_lt (prod_lt xl yl)
  have ha : a < B*B := Barrett.fits_mid xl yh f
  have hb : b < B*B := Barrett.fits_mid xh yh (hi_lt ha)
  have hc : c < B*B := Barrett.fits_mid xh yl (lo_lt a)
  have sum : b+c/B = Barrett.estimate x y := rfl
  have hs : b+c/B < B*B := by
    rw [sum,Barrett.estimate_eq]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < B*B)).mpr
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  dsimp only [estimate]
  rw [mul_eq (lo_lt _) (hi_lt hy),high_eq (lo_lt _) (lo_lt _),
    mul_eq (hi_lt hx) (lo_lt _),mul_eq (hi_lt hx) (hi_lt hy)]
  have first : addWord ((limbs x).1*(limbs y).1/B) (limbs ((limbs x).1*(limbs y).2)) = limbs a :=
    addWord_eq f (prod_lt xl yh) ha
  have second : addWord (limbs a).2 (limbs ((limbs x).2*(limbs y).2)) = limbs b :=
    addWord_eq (hi_lt ha) (prod_lt xh yh) hb
  have third : addWord (limbs a).1 (limbs ((limbs x).2*(limbs y).1)) = limbs c :=
    addWord_eq (lo_lt a) (prod_lt xh yl) hc
  rw [first,second,third]
  exact stitch hc hs

theorem correct_eq (hy : y < B*B) (hp : p < B) (small : y < 2*p) :
    correct (limbs y) p = if p ≤ y then y-p else y := by
  have lo := lo_lt y
  have hi := hi_lt hy
  have lt : AluOp.apply (.setp .lt 64 false) [(limbs y).1,p] =
      if (limbs y).1 < p then 1 else 0 := by
    simp only [AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
      Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hp,Int.ofNat_lt,decide_eq_true_eq]
  have isZero : AluOp.apply (.setp .eq 64 true) [(limbs y).2,0] =
      if (limbs y).2 = 0 then 1 else 0 := by
    change (if Cmp.eq.on 64 true _ _ then _ else _) = _
    simp only [PtxSym.Block.Scalar.IntOp.signed64 hi (by decide : 0 < B)]
  have choice :
      AluOp.apply .selp [0,p,AluOp.apply (.and 1)
        [if (limbs y).2 = 0 then 1 else 0,if (limbs y).1 < p then 1 else 0]] =
      if p ≤ y then p else 0 := by
    unfold limbs base at *
    dsimp only
    split_ifs <;> first | rfl | omega
  dsimp only [correct]
  rw [lt,isZero,choice]
  split
  · rw [minus_eq _ _ (by omega)]
    unfold limbs base at *
    dsimp
    omega
  · rw [minus_eq _ _ (by omega)]
    unfold limbs base at *
    dsimp
    omega

theorem reduce_eq (hx : x < B*B) (hp : 0 < p) (lim : p < B) :
    reduce (limbs x) (limbs (Barrett.reciprocal p)) p = x%p := by
  obtain ⟨_,le,small⟩ := Barrett.registers hp hx
  unfold reduce
  rw [estimate_eq hx (reciprocal_lt p),timesWord_eq lim (le.trans_lt hx),diff_eq hx le,
    correct_eq ((Nat.sub_le ..).trans_lt hx) lim small]
  exact Barrett.reduce_eq hp hx

theorem multiply_eq {a b : ℕ} (ha : a < B) (hb : b < B) (hp : 0 < p) (lim : p < B) :
    multiply (limbs (Barrett.reciprocal p)) p a b = a*b%p := by
  rw [multiply,mul_eq ha hb,reduce_eq (prod_lt ha hb) hp lim]

theorem squared_eq {a : ℕ} (ha : a < B) (hp : 0 < p) (lim : p < B) :
    squared (limbs (Barrett.reciprocal p)) p a = a*a%p := by
  rw [squared,square_eq ha,reduce_eq (prod_lt ha ha) hp lim]

end SigabaNeo.Lattices.GPU.Reciprocal
