import SigabaNeoStd.Lattices.GPU.Reciprocal

/-! # The Shoup table entries generated on the device -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Shoup

open PtxSym.Block.Scalar.DoubleWord Lachesis

local notation "B" => base

def approx (mu : Pair) (x : ℕ) :=
  plus (plus (high mu.1 x) (low 0 x)) (low mu.2 x)

def times (q p : ℕ) : Pair :=
  (low q p,plus (high q p) (low q 0))

def adjust (r : Pair) (p : ℕ) :=
  let eq := AluOp.apply (.setp .eq 64 true) [r.2,0]
  let a := AluOp.apply (.setp .ge 64 false) [r.2,0]
  let b := AluOp.apply .selp [4294967295,0,a]
  let c := AluOp.apply (.setp .ge 64 false) [r.1,p]
  let d := AluOp.apply .selp [4294967295,0,c]
  let e := AluOp.apply .selp [d,b,eq]
  AluOp.apply (.and 64) [AluOp.apply (.cvt 64 32 false) [e],1]

def code (mu : Pair) (p x : ℕ) :=
  let q := approx mu x
  let r := diff (0,x) (times q p)
  plus (adjust r p) q

variable {x y p : ℕ}

private theorem times_eq (hx : x < B) (hp : p < B) :
    times x p = limbs (x*p) := by
  have h : x*p/B < B := hi_lt (prod_lt hx hp)
  simp only [times,low_eq,high_eq hx hp,plus_eq,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_eq_of_lt h]
  rfl

private theorem adjust_eq (hy : y < B*B) (hp : p < B) :
    adjust (limbs y) p = if p ≤ y then 1 else 0 := by
  have a := lo_lt y
  have b := hi_lt hy
  have eq : AluOp.apply (.setp .eq 64 true) [(limbs y).2,0] =
      if (limbs y).2 = 0 then 1 else 0 := by
    change (if Cmp.eq.on 64 true _ _ then _ else _) = _
    simp only [PtxSym.Block.Scalar.IntOp.signed64 b (by decide : 0 < B)]
  have g {i j : ℕ} (hi : i < B) (hj : j < B) :
      AluOp.apply (.setp .ge 64 false) [i,j] = if j ≤ i then 1 else 0 := by
    simp only [AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Int.ofNat_le,decide_eq_true_eq]
  dsimp only [adjust]
  rw [eq,g b (by decide),g a hp,ite_eq_left (Nat.zero_le ..)]
  unfold limbs base at *
  dsimp only
  split_ifs <;> first | rfl | omega

private theorem approx_eq (hx : x < B) (h : Barrett.estimate (x*B) y < B) :
    approx (limbs y) x = Barrett.estimate (x*B) y := by
  have e : Barrett.estimate (x*B) y = y%B*x/B+y/B*x := by
    simp only [Barrett.estimate,Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide : 0 < B),
      Nat.zero_mul,Nat.zero_div,Nat.zero_mod,Nat.add_zero]
    rw [Nat.mul_comm x,Nat.mul_comm x,Nat.add_comm]
  have hi : (limbs y).1*x/B < B := hi_lt (prod_lt (lo_lt y) hx)
  rw [approx,high_eq (lo_lt y) hx,low_eq,low_eq,plus_eq,plus_eq,Nat.zero_mul,
    Nat.zero_mod,Nat.add_zero,Nat.mod_eq_of_lt hi,Nat.add_mod_mod]
  change (y%B*x/B+y/B*x)%B = _
  rw [← e,Nat.mod_eq_of_lt h]

theorem code_eq (hp : 0 < p) (lim : p < B) (hx : x < p) :
    code (limbs (Barrett.reciprocal p)) p x = Barrett.shoup x p := by
  let t := Barrett.estimate (x*B) (Barrett.reciprocal p)
  have lt := hx.trans lim
  have hb : x*B < B*B := Nat.mul_lt_mul_of_pos_right lt (by decide)
  have le : t*p ≤ x*B := (Barrett.registers hp hb).2.1
  have ht : t < B := Nat.lt_of_mul_lt_mul_right (le.trans_lt (by
    rw [Nat.mul_comm B p]
    exact Nat.mul_lt_mul_of_pos_right hx (by decide)))
  have e := approx_eq lt ht
  have pair : (0,x) = limbs (x*B) := by simp [limbs,Nat.mul_div_cancel _ (by decide : 0 < B)]
  dsimp only [code]
  rw [e,pair,times_eq ht lim,diff_eq hb le,adjust_eq ((Nat.sub_le ..).trans_lt hb) lim,plus_eq,
    Nat.add_comm]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Shoup
