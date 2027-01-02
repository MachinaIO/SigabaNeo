import SigabaNeoStd.Lattices.GPU.Runtime.Negacyclic
import SigabaNeoStd.Lattices.GPU.Runtime.Permutation
import SigabaNeoStd.Lattices.GPU.Runtime.Emitted
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeGadgetDecompose

namespace SigabaNeo.Lattices.GPU.Runtime.Decompose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3700000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := gadgetDecompose_kernel.body

/-! Per-tower gadget decomposition. The output either carries one CRT
tower per retained position or broadcasts each digit to the target ring.
Retained tower indices may be reordered or repeated. -/

open BitOps Coord

structure Input where
  s : Shape
  radix : ℕ
  digits : ℕ
  balanced : Bool
  shift : ℕ
  retained : ℕ
  keep : ℕ → ℕ
  limbs : ℕ
  width : ℕ
  modulus : ℕ → ℕ
  compact : Bool
  small : Bool
  x : ℕ → ℕ

namespace Input

def radixWord (v : Input) := min v.radix B%B
def shiftWord (v : Input) := min v.shift 65
def p (v : Input) (k : ℕ) := if v.compact then B else v.modulus k
def dest (v : Input) (j : ℕ) := if j%2 = 0 then v.p (j/2)%B else inverse (v.p (j/2))
def args (v : Input) :=
  [v.radixWord,v.digits,v.balanced.toNat,v.shiftWord,v.retained,v.limbs,v.width,
   v.compact.toNat,v.small.toNat,inverse v.radixWord,inverse v.retained] ++
    List.ofFn (fun j : Fin v.retained => v.keep j) ++
    List.ofFn (fun j : Fin (2*v.limbs) => v.dest j)
def work (v : Input) := v.s.polys*v.retained*v.s.degree
def rows (v : Input) := if v.small then v.s.rows else v.s.rows*v.retained
def count (v : Input) := v.rows*v.digits*v.s.cols*v.limbs*v.s.degree
def call (v : Input) : Invocation 1 :=
  ⟨v.work,v.s.params v.args,![v.s.matrix v.x],v.width,v.count,.empty,0⟩

def poly (v : Input) (i : ℕ) := i/v.s.degree/v.retained
def row (v : Input) (i : ℕ) := v.poly i/v.s.cols
def col (v : Input) (i : ℕ) := v.poly i%v.s.cols
def r (v : Input) (i : ℕ) := i/v.s.degree%v.retained
def l (v : Input) (i : ℕ) := v.keep (v.r i)
def src (v : Input) (i : ℕ) := (v.poly i*v.s.limbs+v.l i)*v.s.degree+v.s.j i
def q (v : Input) (i : ℕ) := v.s.modulus (v.l i)
def raw (v : Input) (i : ℕ) := v.s.atWord v.x (v.src i)%v.q i
def group (v : Input) (i : ℕ) :=
  if v.small then v.row i else v.row i*v.retained+v.r i
def first (v : Input) (i : ℕ) := if v.small then v.r i else 0
def stop (v : Input) (i : ℕ) := if v.small then v.r i+1 else v.limbs
def offset (v : Input) (i d : ℕ) := ((v.group i*v.digits+d)*v.s.cols+v.col i)*v.limbs
def dst (v : Input) (i d k : ℕ) := (v.offset i d+k)*v.s.degree+v.s.j i

def limb (v : Input) (x : ℕ) := x/v.s.degree%v.limbs
def column (v : Input) (x : ℕ) := x/v.s.degree/v.limbs%v.s.cols
def digit (v : Input) (x : ℕ) := x/v.s.degree/v.limbs/v.s.cols%v.digits
def block (v : Input) (x : ℕ) := x/v.s.degree/v.limbs/v.s.cols/v.digits
def owner (v : Input) (x : ℕ) :=
  let row := if v.small then v.block x else v.block x/v.retained
  let r := if v.small then v.limb x else v.block x%v.retained
  ((row*v.s.cols+v.column x)*v.retained+r)*v.s.degree+v.s.j x

end Input

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  radix : 2 ≤ v.radix
  digits : 0 < v.digits
  retained : 0 < v.retained
  keep : ∀ j < v.retained, v.keep j < v.s.limbs
  limbs : 0 < v.limbs
  width : v.width = 4 ∨ v.width = 8
  target : ∀ k < v.limbs, 0 < v.p k ∧ v.p k ≤ 2^(8*v.width)
  small : v.small = true → v.limbs = v.retained
  compact : v.compact = true → v.width = 8
  limit : v.work < 2^62
  bound : v.count < B

variable {v : Input} {i k d x : ℕ}
namespace Valid
theorem pos (h : Valid v) : 0 < v.work :=
  Nat.mul_pos (Nat.mul_pos h.shape.polys h.retained) h.shape.degree
theorem rows (h : Valid v) : 0 < v.rows := by
  rw [Input.rows];split
  · exact h.shape.rows
  · exact Nat.mul_pos h.shape.rows h.retained

theorem fields (h : Valid v) :
    v.retained < B ∧ v.digits < B ∧ v.limbs < B ∧ v.width < B := by
  have n := h.bound
  have m := (Nat.le_mul_of_pos_right _ h.shape.degree).trans_lt n
  have a := (Nat.le_mul_of_pos_right _ h.limbs).trans_lt m
  have b := (Nat.le_mul_of_pos_right _ h.shape.cols).trans_lt a
  have r : v.s.polys*v.retained < B :=
    (Nat.le_mul_of_pos_right _ h.shape.degree).trans_lt (h.limit.trans (by decide : 2^62 < B))
  refine ⟨(Nat.le_mul_of_pos_left _ h.shape.polys).trans_lt r,
    (Nat.le_mul_of_pos_left _ h.rows).trans_lt b,
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos h.rows h.digits) h.shape.cols)).trans_lt m,
    ?_⟩
  rcases h.width with w|w <;> omega

theorem r (h : Valid v) (i : ℕ) : v.r i < v.retained := Nat.mod_lt _ h.retained
theorem l (h : Valid v) (i : ℕ) : v.l i < v.s.limbs := h.keep _ (h.r i)
theorem q (h : Valid v) (i : ℕ) : 0 < v.q i ∧ v.q i ≤ B :=
  ⟨(by have e : 2 ≤ v.q i := (h.shape.moduli _ (h.l i)).1;omega),
    (h.shape.moduli _ (h.l i)).2.trans h.shape.limit⟩
theorem p (h : Valid v) (hk : k < v.limbs) : 0 < v.p k ∧ v.p k ≤ B := by
  have b : 2^(8*v.width) ≤ B := by
    rcases h.width with w|w
    · rw [w];decide
    · rw [w]
  exact ⟨(h.target _ hk).1,(h.target _ hk).2.trans b⟩
theorem poly (h : Valid v) (hi : i < v.work) : v.poly i < v.s.polys :=
  unpack (unpack hi h.shape.degree) h.retained
theorem row (h : Valid v) (hi : i < v.work) : v.row i < v.s.rows :=
  unpack (h.poly hi) h.shape.cols
theorem col (h : Valid v) (i : ℕ) : v.col i < v.s.cols := Nat.mod_lt _ h.shape.cols
theorem src (h : Valid v) (hi : i < v.work) : v.src i < v.s.count := by
  rw [Shape.count,Shape.stride,Nat.mul_comm v.s.degree,← Nat.mul_assoc]
  exact pack (pack (h.poly hi) (h.l i)) (h.shape.j i)
theorem group (h : Valid v) (hi : i < v.work) : v.group i < v.rows := by
  rw [Input.group,Input.rows]
  split
  · exact h.row hi
  · exact pack (h.row hi) (h.r i)
theorem dst (h : Valid v) (hi : i < v.work) (hd : d < v.digits) (hk : k < v.limbs) :
    v.dst i d k < v.count :=
  pack (pack (pack (pack (h.group hi) hd) (h.col i)) hk) (h.shape.j i)
theorem range (h : Valid v) (i : ℕ) : v.first i < v.stop i ∧ v.stop i ≤ v.limbs := by
  rw [Input.first,Input.stop];split
  · rename_i sm
    rw [h.small sm]
    exact ⟨Nat.lt_succ_self _,h.r i⟩
  · exact ⟨h.limbs,le_rfl⟩
end Valid

end SigabaNeo.Lattices.GPU.Runtime.Decompose
