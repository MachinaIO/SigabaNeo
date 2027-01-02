import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.RawDot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Route
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Multiply

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Matrix
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store Compiled Runtime.Network
variable {u : Buffers} {C : Context}

def atCell (a : Operand) (x : Ram C) (r c i : ℕ) :=
  let p := a.spot r c i
  x.word p.slot p.start a.w

@[simp] theorem cell_eq (a : Operand) (x : Ram C) (row col i : ℕ) (r : C.Input) :
    (atCell a x row col i).read r = (a.atCell (Ram.read x r) row col i).value :=
  Ram.read_word ..

private theorem cells_eq {m : ℕ} (a : Operand) (x : Ram C)
    (row col : Fin m → ℕ) (i : ℕ) (r : C.Input) :
    RawDot.value (fun j ↦ atCell a x (row j) (col j) i) r =
    fun j ↦ (a.atCell (x.read r) (row j) (col j) i).value := by
  funext j
  exact cell_eq ..

def coefficient (q : Multiply) (u : Buffers) (i n c : ℕ) (x : Ram C) (k : ℕ) :=
  let b := q.plan u i n
  let z := b.z c
  let j := b.coeff c k
  let a := RawDot.dot (q.p z)
    (fun h : Fin b.inner ↦ atCell (q.x z) x (b.row c) h j)
    (fun h ↦ atCell (q.y z) x h (b.col c) j)
  if b.acc then Modular.add64 a (atCell (q.plus z) x (b.row c) (b.col c) j) (q.p z) else a

theorem coefficient_eq (q : Multiply) (u : Buffers) (i n c : ℕ) (x : Ram C)
    (k : ℕ) (r : C.Input) :
    (coefficient q u i n c x k).read r % 2^(8*q.w) =
      (q.job u i n (Ram.read x r) c).result (q.plan u i n) k := by
  simp only [coefficient,apply_ite (fun t : NatWire C ↦ t.read r),Modular.add64_eq,
    RawDot.dot_eq,cell_eq]
  let b := q.plan u i n
  let z := b.z c
  rw [cells_eq (m:=b.inner) (q.x z) x (fun _ ↦ b.row c) (fun j ↦ j) (b.coeff c k),
    cells_eq (m:=b.inner) (q.y z) x (fun j ↦ j) (fun _ ↦ b.col c) (b.coeff c k)]
  rfl

def chunk (q : Multiply) (u : Buffers) (i n : ℕ) : Kernel u (q.execute u i n) where
  gates _ x :=
    let b := q.plan u i n
    route u q.w 64 b.blocks (fun c ↦ q.output (b.z c) (b.poly c) (b.start c)) b.extent x
      fun c ↦ ports q.w 64 fun j ↦
        if j < b.extent c then coefficient q u i n c (wires u x) j else lit 0
  correct _ x r := by
    let b := q.plan u i n
    refine route_eq _ _ _ _ _ (fun c j ↦
      (q.job u i n (view u (x.bits r)) c).result b j) ?_
    intro c _ j hj
    have le : b.extent c ≤ 64 := min_le_left ..
    rw [ports_extracts _ _ _ (hj.trans_le le),ite_eq_left hj,coefficient_eq,read_wires]

def multiply (q : Multiply) (u : Buffers) : Kernel u (q.apply u) :=
  Pass.chunks _ _ (chunk q u)

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Matrix
