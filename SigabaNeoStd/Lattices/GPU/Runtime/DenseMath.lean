import SigabaNeoStd.Lattices.GPU.Runtime.DenseArgs

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Dense
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Dense} {P : Machine (v.call (.dense f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.dense f)).Id} {i k j b x : ℕ}

/-! Source offsets for dense products. Casts to the machine word ring
are confined to address calculations. Final offsets are natural indices. -/
open Mod64

def leftBase (v : Input) (i k : ℕ) :=
  plus (v.start i) (low (plus (low (v.row i) v.terms) k) v.s.stride)
def colWord (v : Input) (i k : ℕ) := plus (v.col i) (low k v.s.cols)
def rightBase (v : Input) (i k : ℕ) := plus (v.start i) (low (colWord v i k) v.s.stride)
def offsetY (v : Input) (i j : ℕ) :=
  plus (minus (v.s.j i) j) (IntOp.choose v.s.degree 0 (IntOp.ltU 64 (v.s.j i) j))
def signedAddr (f : Dense) (v : Input) (i k j : ℕ) :=
  let y := offsetY v i j
  let z := AluOp.apply (.setp .eq 64 true) [f.perLimb.toNat,0]
  IntOp.choose (plus y (low (colWord v i k) v.s.degree)) (plus (rightBase v i k) y) z

theorem xAddr (h : Valid v (.dense f)) (hi : i < v.s.count) (hk : k < v.terms)
    (hj : j < f.length v) :
    plus (leftBase v i k) (IntOp.choose j (v.s.j i) (IntOp.bit f.convolution)) =
      f.lhs v i k j := by
  rw [IntOp.choose_eq]
  change plus _ (f.ix v i j) = _
  apply Mod64.eq (plus_lt ..) ((lhs_lt h hi hk hj).trans h.left)
  simp only [leftBase,lhs,cast_plus,cast_low,Nat.cast_add,Nat.cast_mul];ring

theorem offsetY_eq (h : Valid v (.dense f)) (i : ℕ) (hj : j < f.length v) :
    offsetY v i j = iy v i j := by
  have b := hj.trans_le (length_le h)
  have a := h.shape.j i
  have n := h.shape.small.2.2.1
  rw [offsetY,IntOp.ltU_eq (a.trans n) (b.trans n),IntOp.choose_eq,minus_eq _ _ (by
    unfold base;omega),plus_eq,Nat.mod_add_mod,iy]
  simp only [decide_eq_true_eq]
  unfold base
  split <;> omega

theorem rhsFull (h : Valid v (.dense f)) (hk : k < v.terms) (hj : j < f.length v)
    (full : (f.compact && !f.perLimb) = false) (i : ℕ) :
    plus (rightBase v i k) (offsetY v i j) = f.rhs v i k j := by
  rw [offsetY_eq h i hj]
  apply Mod64.eq (plus_lt ..) ((rhs_lt h i hk hj).trans h.right)
  simp only [rightBase,colWord,rhs,full,Bool.false_eq_true,ite_false,column,cast_plus,cast_low,
    Nat.cast_add,Nat.cast_mul];ring

theorem yAddr (h : Valid v (.dense f)) (hk : k < v.terms) (hj : j < f.length v)
    (compact : f.compact = true) (i : ℕ) : f.signedAddr v i k j = f.rhs v i k j := by
  rw [signedAddr,eq64 (bool_lt f.perLimb) (by decide),IntOp.choose_eq]
  cases shared : f.perLimb
  · simp only [Bool.toNat_false,decide_true,ite_true]
    rw [offsetY_eq h i hj]
    apply Mod64.eq (plus_lt ..) ((rhs_lt h i hk hj).trans h.right)
    simp only [rhs,compact,shared,Bool.not_false,Bool.and_self,ite_true,column,colWord,
      cast_plus,cast_low,Nat.cast_add,Nat.cast_mul]
    ring
  · exact rhsFull h hk hj (by simp [shared]) i

theorem yWidth (f : Dense) (v : Input) (compact : f.compact = true) :
    (v.right (.dense f)).width = 8 := by simp [Input.right,compact]

theorem xExtend (f : Dense) (v : Input) (w : v.s.width = 4) (i k j : ℕ) :
    IntOp.extend (f.left v i k j) = f.left v i k j := by
  apply IntOp.extend_eq
  have b := (v.left (.dense f)).fits (f.lhs v i k j)
  change _ < 2^(8*v.s.width) at b
  rw [w] at b
  exact b

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Dense
