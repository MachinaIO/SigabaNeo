import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixLoop
import SigabaNeoStd.GPU.PTX.Block.SharedArray
import SigabaNeoStd.GPU.PTX.Block.CommonReads

/-! # The partial sums array of a matrix tile -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

def name := (raw_matrix_mul_kernel.vars 0).vars[13].name
def area (c : ℕ) := SharedArray.region name c 8 256
def cell (c i : ℕ) := SharedArray.cell name c 8 i

theorem location (t : b.Lanes) (hi : i < 256) :
    SharedArray.Address ((b.prog heap).env t) name t.1 8 i (1024+8*i) := by
  exact PtxSym.Block.shared (d:=raw_matrix_mul_kernel) (ℓ:=b.call heap)
    (align:=8) (base:=1024) (size:=2048) (i:=8*i) rfl rfl t.1 t.2
    (by decide) (by decide) (by decide) (by omega) (by omega)

theorem area_read {l : Loc} (x : area k l) : ¬d.input b c l := by
  rintro (⟨_,_,h⟩|y)
  · obtain ⟨_,_,_,_,rfl⟩ := x
    cases h
  · obtain ⟨_,_,rfl⟩ := Job.read_heap y
    obtain ⟨_,_,_,_,eq⟩ := x
    cases eq

theorem area_dest {l : Loc} (x : area k l) : ¬d.dest b c l := by
  rintro ⟨_,_,_,_,rfl⟩
  obtain ⟨_,_,_,_,eq⟩ := x
  cases eq

theorem linear (a : Fin 256) : xLane a + 64*yLane a = a.val := Nat.mod_add_div a.val 64

theorem atCell (a : Fin 256) :
    ofInt 32 ((↑(((1024+(yLane a <<< 9)%2^32)%2^32+(xLane a <<< 3)%2^32)%2^32:ℕ):ℤ)+0)
      = 1024+8*a.val := by
  have := x64 a
  have := y4 a
  have := linear a
  rw [Int.add_zero,asNat,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  omega

def splitMem (b : Plan) (ds : ℕ → Job) (M : Mem) : Mem :=
  SharedArray.fill M name b.blocks 8 256 (fun i => (ds i).part b i)

def Middle (b : Plan) (d : Job) (heap : List Alloc) (c : b.Index) (M : Mem) : Prop :=
  (∀ l, d.input b c l → M l = (b.prog heap).init l) ∧
  SharedArray.Holds M name c 8 256 (d.part b c)

theorem staged {ds : ℕ → Job} (c : b.Index) :
    Middle b (ds c) heap c (splitMem b ds (b.prog heap).init) :=
  ⟨fun _ h => SharedArray.outside (by decide) (fun _ _ x => area_read x h),
    SharedArray.filled c.isLt⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
