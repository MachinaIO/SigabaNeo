import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeBoot

namespace SigabaNeo.Lattices.GPU.Runtime.Decompose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7400000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {d k j z : ℕ}

open IntOp
def rowReg (v : Input) (i : ℕ) := divWord (v.poly i) v.s.cols (inverse v.s.cols)
def groupReg (v : Input) (i : ℕ) :=
  let row := rowReg v i
  IntOp.choose row (plus (low row v.retained) (v.r i))
    (AluOp.apply (.setp .ne 64 true) [v.small.toNat,0])

theorem group_eq (h : Valid v) (hi : i < v.work) : groupReg v i = v.group i := by
  have b := (h.poly hi).trans h.shape.small.2.2.2.2.2
  rw [groupReg,nzFlag,choose_eq,rowReg,div_eq b h.shape.cols h.shape.small.2.1,Input.group]
  split
  · rfl
  have bd := Coord.pack (h.row hi) (h.r i)
  have s : v.s.rows ≤ v.s.polys := Nat.le_mul_of_pos_right _ h.shape.cols
  have u : v.s.polys*v.retained ≤ v.work := Nat.le_mul_of_pos_right _ h.shape.degree
  rw [Coord.low_add]
  exact Nat.mod_eq_of_lt ((bd.trans_le ((Nat.mul_le_mul_right _ s).trans u)).trans
    (h.limit.trans (by decide : 2^62 < B)))

theorem first_eq (v : Input) (i : ℕ) :
    IntOp.choose (v.r i) 0 (AluOp.apply (.setp .ne 64 true) [v.small.toNat,0]) = v.first i := by
  rw [nzFlag,choose_eq,Input.first]

theorem stop_eq (h : Valid v) (i : ℕ) :
    IntOp.choose (plus (v.r i) 1) v.limbs
      (AluOp.apply (.setp .ne 64 true) [v.small.toNat,0]) = v.stop i := by
  rw [nzFlag,choose_eq,inc (Nat.lt_of_le_of_lt (h.r i) h.fields.1),Input.stop]

theorem startDigits (h : Valid v) (d : Device v.call P L code) (hi : i < v.work) :
    Through P t R W M (v.roundedAt L i) M (v.digitAt L i 0) := by
  have take := congrArg some ((zero64 h.fields.2.1).trans (decide_eq_false (Nat.ne_of_gt h.digits)))
  have group := congrArg some (congrArg (fun x => low x v.digits) (group_eq h hi))
  have col := congrArg some (remAdd_eq ((h.poly hi).trans h.shape.small.2.2.2.2.2)
    h.shape.cols h.shape.small.2.1)
  refine through (path:=.block 1 [] (.branch false (.block 20 [] .stop))) (d.code t) ?_
  exact path%[1,take,20,rfl,rfl,rfl,rfl,group,col,congrArg some (first_eq v i),
    congrArg some (stop_eq h i),kept% 28]

namespace Input

def divided (v : Input) (L : PtxHeapLayout 1 1) (i j : ℕ) :=
  point 152 ([(139,v.remaining i j/v.radix),(104,v.remaining i j),(121,j)] ++ v.fixed L i)

def compared (v : Input) (L : PtxHeapLayout 1 1) (i j : ℕ) :=
  point 154 ([(147,v.rem i j),(139,v.remaining i j/v.radix),(121,j)] ++ v.fixed L i)

def contrast (v : Input) (L : PtxHeapLayout 1 1) (i j : ℕ) :=
  point 166 ([(151,IntOp.bit (v.flip i j)),(148,tail v i j),(147,v.rem i j),
    (139,v.remaining i j/v.radix),(121,j)] ++ v.fixed L i)

def inner (v : Input) (L : PtxHeapLayout 1 1) (i j : ℕ) : Bindings :=
  [(164,v.offset i j),(158,v.mag i j),(159,IntOp.bit (v.minus i j)),
    (104,v.remaining i (j+1)),(121,j)] ++ v.fixed L i

def emit (v : Input) (L : PtxHeapLayout 1 1) (i j : ℕ) := point 176 (v.inner L i j)

end Input

theorem divide (h : Valid v) (d : Device v.call P L code) (i j : ℕ) :
    Through P t R W M (v.digitAt L i j) M (v.compared L i j) := by
  refine Through.chain (z:=v.divided L i j) (N:=M) ?_ ?_
  · have eq := zero64 (radix_lt v)
    by_cases z : v.radixWord = 0
    · have take := congrArg some (eq.trans (decide_eq_true z))
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,congrArg some (quotientZero h i j z),kept% 34]
    · have take := congrArg some (eq.trans (decide_eq_false z))
      refine through (path:=.block 2 [] (.branch false (.block 6 [] .stop))) (d.code t) ?_
      exact path%[2,take,6,rfl,rfl,congrArg some (quotient h i j z),kept% 34]
  ·
    refine through (path:=.block 2 [] .stop) (d.code t) ?_
    exact path%[2,rfl,rfl,congrArg some (residue h i j),kept% 34]

theorem compareDigit (h : Valid v) (d : Device v.call P L code) (i j : ℕ) :
    Through P t R W M (v.compared L i j) M (v.contrast L i j) := by
  have cmp := inactive_eq h i j
  cases a : v.balanced && decide (v.rem i j ≠ 0) <;> rw [a] at cmp
  · have take := congrArg some cmp
    refine through (path:=.block 5 [] (.branch true .stop)) (d.code t) ?_
    exact path%[5,take,rfl,rfl,congrArg some (skip_eq v i j a),kept% 36]
  · have take := congrArg some cmp
    refine through (path:=.block 5 [] (.branch false (.block 6 [] .stop))) (d.code t) ?_
    exact path%[5,take,6,rfl,rfl,congrArg some (test_eq h i j a),kept% 36]

def offsetWord (v : Input) (i j : ℕ) :=
  low (plus (v.col i) (low (plus (low (v.group i) v.digits) j) v.s.cols)) v.limbs

theorem offsetWord_eq (h : Valid v) (hi : i < v.work) (hj : j < v.digits) :
    offsetWord v i j = v.offset i j := by
  have a := Nat.mul_le_mul_right v.limbs
    (Coord.pack (Coord.pack (h.group hi) hj) (h.col i)).le
  have b := (Nat.le_mul_of_pos_right _ h.shape.degree).trans_lt h.bound
  simp only [offsetWord,low_eq,plus_eq,base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  rw [Nat.add_comm (v.col i)]
  exact Nat.mod_eq_of_lt (a.trans_lt b)

theorem digit (h : Valid v) (d : Device v.call P L code) (hi : i < v.work) (hj : j < v.digits) :
    Through P t R W M (v.digitAt L i j) M (v.emit L i j) := by
  refine (divide h d i j).chain ((compareDigit h d i j).chain ?_)
  obtain ⟨a,b⟩ := h.range i
  have l := b.trans_lt h.fields.2.2.1
  have n : taken (geU 64 (v.first i) (v.stop i)) = false := by
    rw [geU_eq (a.trans l) l,taken_bit,decide_eq_false (Nat.not_le.mpr a)]
  have take := congrArg some n
  refine through (path:=.block 9 [] (.branch false .stop)) (d.code t) ?_
  exact path%[9,take,rfl,rfl,congrArg some (offsetWord_eq h hi hj),
    congrArg some (digitMagnitude h i j),congrArg some (digitSign v i j),
    congrArg some (advance h i j),kept% 33]

end SigabaNeo.Lattices.GPU.Runtime.Decompose
