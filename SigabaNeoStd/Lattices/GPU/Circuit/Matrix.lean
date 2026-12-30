import SigabaNeoStd.Lattices.GPU.Run.Matrix.Execution
import SigabaNeoStd.Lattices.GPU.Circuit.Vector
import SigabaNeoStd.Lattices.GPU.Circuit.Reduction

/-! # ABI v1 parallel RNS matrix operations

The table is an arbitrary parameter shared by the call and the subcircuit.
The circuit has precisely the matrix ports of the IR. Each theorem covers
every pair of input bit patterns and all bytes of the supplied table.
-/
namespace SigabaNeo.Lattices.GPU.Matrix

open Fixed Hardware Hardware.PTX PtxSym
open Fixed.Unsigned (Word U64)

structure Parameters where
  shape : Shape
  table : ByteArray
  valid : ValidShape shape
  table_size : table.size = 8*shape.tableWords
  fits : 8*shape.words*3 + 8*shape.tableWords + (68*1024*1024 + 120) < 2^47

namespace Parameters

abbrev N (p : Parameters) := p.shape.words
abbrev pos (p : Parameters) := p.valid.positive
def q (p : Parameters) := p.shape.modulus p.table

def unaryCall (p : Parameters) (x : ByteArray) : Call 2 :=
  ⟨Grid.config (Grid.blocksFor p.N), p.shape.params, ![x,p.table], fun _ => 8*p.N, 0⟩

def binaryCall (p : Parameters) (x y : ByteArray) : Call 3 :=
  ⟨Grid.config (Grid.blocksFor p.N), p.shape.params, ![x,y,p.table], fun _ => 8*p.N, 0⟩

theorem unary_fits (p : Parameters) (x : ByteArray) (hx : x.size = 8*p.N) :
    (p.unaryCall x).Fits 0 := by
  have h := p.fits
  simp [unaryCall, Call.Fits, Fin.sum_univ_two, Shape.params, p.table_size, hx, N]
  omega

theorem binary_fits (p : Parameters) (x y : ByteArray)
    (hx : x.size = 8*p.N) (hy : y.size = 8*p.N) : (p.binaryCall x y).Fits 0 := by
  have h := p.fits
  simp [binaryCall, Call.Fits, Fin.sum_univ_succ, Shape.params, p.table_size, hx, hy, N]
  omega

end Parameters

def matrixAdd (p : Parameters) :=
  binaryCircuit ⟨"MatrixAddRns", by decide⟩ p.pos p.pos p.pos
    fun a b i => Rns.addMod (p.q i) (a i) (b i)

def matrixSub (p : Parameters) :=
  binaryCircuit ⟨"MatrixSubRns", by decide⟩ p.pos p.pos p.pos
    fun a b i => Rns.subMod (p.q i) (a i) (b i)

def matrixNegate (p : Parameters) :=
  unaryCircuit ⟨"MatrixNegateRns", by decide⟩ p.pos p.pos fun a i =>
    (Word.choose ((a i).eq (.lit 0)) (.lit 0) (.lit (p.q i))).sub (a i)

def matrixAddGPU (p : Parameters) :=
  binaryWith p.pos p.pos p.pos matrixAddArt p.binaryCall fun a b i => add (p.q i) (a i) (b i)

def matrixSubGPU (p : Parameters) :=
  binaryWith p.pos p.pos p.pos matrixSubArt p.binaryCall fun a b i => sub (p.q i) (a i) (b i)

def matrixNegateGPU (p : Parameters) :=
  unaryWith p.pos p.pos matrixNegArt p.unaryCall fun a i => neg (p.q i) (a i)

theorem matrixAdd_correct (p : Parameters) :
    (matrixAddGPU p).Correct (matrixAdd p) .grounded := by
  unfold matrixAddGPU matrixAdd
  refine binary_with_correct matrixAdd_ptx_decoded p.binary_fits ?_ (fun a b x i _ =>
    Rns.addMod_value (p.q i) (a i) (b i) x)
  intro u v hu hv
  exact terminates .add p.shape p.valid ![u,v,p.table]
    (by intro j; change Fin 3 at j; fin_cases j
        · exact hu
        · exact hv
        · exact p.table_size)

theorem matrixSub_correct (p : Parameters) :
    (matrixSubGPU p).Correct (matrixSub p) .grounded := by
  unfold matrixSubGPU matrixSub
  refine binary_with_correct matrixSub_ptx_decoded p.binary_fits ?_ (fun a b x i _ =>
    Rns.subMod_value (p.q i) (a i) (b i) x)
  intro u v hu hv
  exact terminates .sub p.shape p.valid ![u,v,p.table]
    (by intro j; change Fin 3 at j; fin_cases j
        · exact hu
        · exact hv
        · exact p.table_size)

theorem matrixNegate_correct (p : Parameters) :
    (matrixNegateGPU p).Correct (matrixNegate p) .grounded := by
  unfold matrixNegateGPU matrixNegate
  refine unary_with_correct matrixNeg_ptx_decoded p.unary_fits ?_ ?_
  · intro u hu
    exact terminates .neg p.shape p.valid ![u,p.table]
      (by intro j; change Fin 2 at j; fin_cases j
          · exact hu
          · exact p.table_size)
  · intro C a x i _
    simp only [Word.value_sub, Word.value_choose, Word.value_eq, Word.value_lit, neg]
    exact congrArg (fun z => z - (a i).value x) (if_congr decide_eq_true_iff rfl rfl)

end SigabaNeo.Lattices.GPU.Matrix
