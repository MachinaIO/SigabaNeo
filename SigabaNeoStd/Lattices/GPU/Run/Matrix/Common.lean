import SigabaNeoStd.Lattices.GPU.Run.Table
import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Grid.Launch
import SigabaNeoStd.GPU.PTX.Grid.Index
import SigabaNeoStd.Lattices.GPU.Decode.MatrixAdd
import SigabaNeoStd.Lattices.GPU.Decode.MatrixSub
import SigabaNeoStd.Lattices.GPU.Decode.MatrixNeg

namespace SigabaNeo.Lattices.GPU.Matrix

open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The caller provides the standard table view. Element zero in a row
is q. The other 49,167 words are left unconstrained. -/
structure Shape where
  limbs : ℕ
  degree : ℕ
  polys : ℕ

def Shape.words (p : Shape) := p.limbs * p.degree * p.polys
def Shape.tableWords (p : Shape) := 49168 * p.limbs
def Shape.limb (p : Shape) (i : ℕ) := i / p.degree % p.limbs
def Shape.modulus (p : Shape) (table : ByteArray) (i : ℕ) :=
  wordAt table (49168 * p.limb i)
def Shape.params (p : Shape) := [UInt64.ofNat p.limbs, UInt64.ofNat p.degree, UInt64.ofNat p.polys]

structure ValidShape (p : Shape) : Prop where
  limbs_pos : 0 < p.limbs
  degree_pos : 0 < p.degree
  polys_pos : 0 < p.polys
  grid : p.words ≤ (2^31-1)*256

theorem ValidShape.positive {p : Shape} (h : ValidShape p) : 0 < p.words :=
  Nat.mul_pos (Nat.mul_pos h.limbs_pos h.degree_pos) h.polys_pos

theorem ValidShape.bounds {p : Shape} (h : ValidShape p) :
    p.words < 2^64 ∧ p.limbs < 2^64 ∧ p.degree < 2^64 ∧ p.polys < 2^64 := by
  have he : p.words < 2^64 := by have := h.grid; omega
  have h1 := Nat.le_mul_of_pos_right (p.limbs * p.degree) h.polys_pos
  have h2 := Nat.le_mul_of_pos_right p.limbs h.degree_pos
  have h3 := Nat.le_mul_of_pos_left p.degree h.limbs_pos
  have h4 := Nat.le_mul_of_pos_left p.polys (Nat.mul_pos h.limbs_pos h.degree_pos)
  unfold Shape.words at *
  omega

inductive Op where
  | add | sub | neg
  deriving DecidableEq

def Op.program : Op → PtxProgram
  | .add => matrixAdd_prog
  | .sub => matrixSub_prog
  | .neg => matrixNeg_prog

abbrev Op.code (m : Op) := m.program.decoded.body

def Op.tableSlot : Op → ℕ
  | .neg => 1
  | _ => 2

def Op.exitPC : Op → ℕ
  | .neg => 62
  | _ => 67

theorem Op.sregs (m : Op) : m.program.decoded.sregs = [.ctaid .x, .ntid .x, .tid .x] := by
  cases m <;> rfl

theorem Op.kernel (m : Op) : ∃ n0 n1 n2 n3 n4 n5,
    KernelOk m.program.decoded m.code n0 n1 n2 n3 n4 n5 := by
  cases m
  · refine ⟨"lattice_matrix_add_rns64_param_0", "lattice_matrix_add_rns64_param_1", "lattice_matrix_add_rns64_param_2",
      "lattice_matrix_add_rns64_param_3", "lattice_matrix_add_rns64_param_4", "lattice_matrix_add_rns64_param_5", ?_⟩
    unfold Op.code Op.program
    check_abi matrixAdd_prog matrixAdd_kernel
  · refine ⟨"lattice_matrix_sub_rns64_param_0", "lattice_matrix_sub_rns64_param_1", "lattice_matrix_sub_rns64_param_2",
      "lattice_matrix_sub_rns64_param_3", "lattice_matrix_sub_rns64_param_4", "lattice_matrix_sub_rns64_param_5", ?_⟩
    unfold Op.code Op.program
    check_abi matrixSub_prog matrixSub_kernel
  · refine ⟨"lattice_matrix_neg_rns64_param_0", "lattice_matrix_neg_rns64_param_1", "lattice_matrix_neg_rns64_param_2",
      "lattice_matrix_neg_rns64_param_3", "lattice_matrix_neg_rns64_param_4", "lattice_matrix_neg_rns64_param_5", ?_⟩
    unfold Op.code Op.program
    check_abi matrixNeg_prog matrixNeg_kernel

theorem Op.exit (m : Op) : m.code[m.exitPC]? = some (none, .exit) := by
  cases m <;> rfl

/-- Live values passed to the lane bound check. -/
def pointers (pA iD oD : UInt64) (i : ℕ) : SymRegs :=
  [(3,pA), (4,iD), (5,oD), (12,UInt64.ofNat i)]

def args (iD oD : UInt64) (i : ℕ) (p : Shape) : SymRegs :=
  [(4,iD), (5,oD), (12,UInt64.ofNat i), (17,UInt64.ofNat p.limbs), (18,UInt64.ofNat p.degree)]

def startData (iD oD : UInt64) (i : ℕ) (p : Shape) (tableA : UInt64) : SymRegs :=
  [(5,oD), (12,UInt64.ofNat i), (17,UInt64.ofNat p.limbs), (18,UInt64.ofNat p.degree),
    (23,iD), (24,tableA)]

theorem index64 {c t : ℕ} (hc : c < 2^31) (ht : t < 256) : c * 256 + t < 2^64 := by omega

end SigabaNeo.Lattices.GPU.Matrix
