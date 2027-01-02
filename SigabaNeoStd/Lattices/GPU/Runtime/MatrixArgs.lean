import SigabaNeoStd.Lattices.GPU.Runtime.Negacyclic
import SigabaNeoStd.Lattices.GPU.Runtime.Power
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeMatrixMul

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3900000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := matrixMul_kernel.body

/-! Matrix multiplication has three operand layouts. All use the same PTX
entry and output shape. Frame sizes are counted in words of the given width.
In the gadget layout the output rows already include the digit and CRT axes. -/
open BitOps

structure Input where
  s : Shape
  terms : ℕ
  x : ℕ → ℕ
  y : ℕ → ℕ

structure Dense where
  convolution : Bool
  compact : Bool
  perLimb : Bool

structure Strided where
  matrix : ℕ
  row : ℕ
  coeff : ℕ

structure Gadget where
  base : ℕ → ℕ

inductive Form
  | dense (f : Dense)
  | strided (f : Strided)
  | gadget (f : Gadget)

def Form.tag : Form → ℕ
  | .dense f => f.convolution.toNat
  | .strided _ => 2
  | .gadget _ => 3

def Form.entry : Form → ℕ
  | .dense _ => 640
  | .strided _ => 316
  | .gadget _ => 26

def Form.extra (s : Shape) (n : ℕ) : Form → List ℕ
  | .dense f => [f.compact.toNat,f.perLimb.toNat]
  | .strided f => [f.matrix,f.row,f.coeff]
  | .gadget f => inverse n :: List.ofFn (fun l : Fin s.limbs => f.base l)

def Dense.unitSize (f : Dense) (s : Shape) :=
  if f.compact && !f.perLimb then s.degree else s.stride

def Strided.xSize (f : Strided) (s : Shape) := (s.polys-1)*f.matrix+s.stride
def Strided.ySize (f : Strided) (s : Shape) (n : ℕ) :=
  (s.polys-1)*f.row+(s.degree-1)*f.coeff+n

namespace Input
def args (v : Input) (f : Form) := v.terms :: f.tag :: f.extra v.s v.terms
def groups (v : Input) := (v.s.rows-1)/v.terms/v.s.limbs/2+1

def left (v : Input) : Form → Buffer
  | .dense _ => ⟨v.s.width,v.s.rows*v.terms*v.s.stride,v.x⟩
  | .strided f => ⟨v.s.width,f.xSize v.s,v.x⟩
  | .gadget _ => ⟨8,1,v.x⟩
def right (v : Input) : Form → Buffer
  | .dense f => ⟨if f.compact then 8 else v.s.width,v.terms*v.s.cols*f.unitSize v.s,v.y⟩
  | .strided f => ⟨8,f.ySize v.s v.terms,v.y⟩
  | .gadget _ => ⟨8,v.groups*v.s.cols,v.y⟩

def call (v : Input) (f : Form) : Invocation 2 :=
  ⟨v.s.count,v.s.params (v.args f),![v.left f,v.right f],v.s.width,v.s.count,.empty,0⟩

def poly (v : Input) (i : ℕ) := i/v.s.stride
def row (v : Input) (i : ℕ) := v.poly i/v.s.cols
def col (v : Input) (i : ℕ) := v.poly i%v.s.cols
def slot (v : Input) (i : ℕ) := i%v.s.stride
def start (v : Input) (i : ℕ) := v.slot i-v.s.j i

def tail (v : Input) (L : PtxHeapLayout 2 1) :=
  plus (plus L.paramsAddr (scaled (low v.s.limbs 3) 3)) 72

def shared (v : Input) (L : PtxHeapLayout 2 1) : Bindings :=
  [(7,L.inViewsDescAddr),(8,L.paramsAddr),(10,v.s.cols),(11,inverse v.s.cols),
   (12,inverse v.s.degree),(13,inverse v.s.limbs),(14,v.s.limbs),(15,v.s.degree),
   (16,v.s.stride),(17,inverse v.s.stride),(18,v.s.width),(22,v.tail L),(23,v.terms),
   (25,L.outViewsDescAddr)]

def selected (v : Input) (L : PtxHeapLayout 2 1) (f : Form) (t : (v.call f).Id) :=
  point f.entry ([(0,t.1.val),(1,256),(2,t.2.val),(3,(v.call f).blocks),
    (9,v.s.rows),(19,low v.s.limbs 3),(24,f.tag)] ++ v.shared L)
end Input

structure Valid (v : Input) (f : Form) : Prop where
  shape : v.s.Valid
  terms : 0 < v.terms
  limitTerms : v.terms < B
  left : (v.left f).count < B
  right : (v.right f).count < B
  strides : ∀ g, f = .strided g → g.matrix < B ∧ g.row < B ∧ g.coeff < B

variable {v : Input} {f : Form} {i j : ℕ}
namespace Valid
theorem pos (h : Valid v f) : 0 < v.s.count := h.shape.count
theorem limit (h : Valid v f) : v.s.count < 2^62 := h.shape.bound
theorem small (h : Valid v f) (hi : i < v.s.count) : i < B :=
  hi.trans (h.limit.trans (by decide))
theorem poly (h : Valid v f) (hi : i < v.s.count) : v.poly i < v.s.polys :=
  Coord.unpack hi h.shape.stride
theorem row (h : Valid v f) (hi : i < v.s.count) : v.row i < v.s.rows :=
  Coord.unpack (h.poly hi) h.shape.cols
theorem col (h : Valid v f) (i : ℕ) : v.col i < v.s.cols :=
  Nat.mod_lt _ h.shape.cols
theorem slot (h : Valid v f) (i : ℕ) : v.slot i < v.s.stride :=
  Nat.mod_lt _ h.shape.stride
theorem slot_eq (v : Input) (i : ℕ) : v.slot i%v.s.degree = v.s.j i :=
  Nat.mod_mod_of_dvd _ (dvd_mul_right ..)
theorem j_le (v : Input) (i : ℕ) : v.s.j i ≤ v.slot i :=
  (slot_eq v i).symm.trans_le (Nat.mod_le ..)
theorem atSlot (h : Valid v f) (i : ℕ) (hj : j < v.s.degree) :
    v.start i + j < v.s.stride := by
  have s := h.slot i
  have p : v.slot i / v.s.degree < v.s.limbs :=
    Coord.unpack (by rw [Shape.stride,Nat.mul_comm] at s;exact s) h.shape.degree
  have a := Nat.div_add_mod' (v.slot i) v.s.degree
  rw [slot_eq] at a
  rw [Shape.stride,Nat.mul_comm]
  have b := Coord.pack p hj
  unfold Input.start
  omega
theorem size (h : Valid v f) :
    low (low v.s.cols v.s.rows) v.s.stride = v.s.count := by
  rw [← Regs.stride h.shape]
  exact Regs.product h.shape

end Valid

theorem tail_eq (v : Input) (L : PtxHeapLayout 2 1) :
    v.tail L = tailAddr L.paramsAddr v.s.limbs := by
  simp only [Input.tail,tailAddr,plus_eq,scaled_eq (by decide : 3 ≤ 64),low_eq,
    Nat.mod_mul_mod]
  rw [Nat.mul_assoc,show (3:ℕ)*2^3 = 24 from rfl]

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul
