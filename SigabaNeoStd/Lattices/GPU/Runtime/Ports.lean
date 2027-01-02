import SigabaNeoStd.GPU.Certificate
import SigabaNeoStd.GPU.PTX.Block.Word
import SigabaNeoStd.GPU.PTX.Block.Cuts
import SigabaNeoStd.Lattices.GPU.Runtime.Lanes

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-! An invocation carries its physical word widths. The planner saturates
the grid size at the CUDA X limit. The remaining elements stay on the same
grid, with each lane advancing by the total thread count. -/

structure Buffer where
  width : ℕ
  count : ℕ
  data : ℕ → ℕ

namespace Buffer

def size (v : Buffer) := v.width * v.count

def get (v : Buffer) (i : ℕ) := v.data i % 2^(8*v.width)

def encode (v : Buffer) : ByteArray :=
  ⟨Array.ofFn fun j : Fin v.size =>
    UInt8.ofNat (bits (v.get (j.val/v.width)) (8*(j.val%v.width)) 8)⟩

theorem size_encode (v : Buffer) : v.encode.size = v.size := by
  simp [encode,ByteArray.size]

theorem fits (v : Buffer) (i : ℕ) : v.get i < 2^(8*v.width) :=
  Nat.mod_lt _ (by positivity)

theorem byte {v : Buffer} {i j : ℕ} (hi : i < v.count) (hj : j < v.width) :
    (v.encode.data.getD (v.width*i+j) 0).toNat = bits (v.get i) (8*j) 8 := by
  have pos := Nat.zero_lt_of_lt hj
  have b : v.width*i+j < v.encode.data.size := by
    change _ < v.encode.size
    rw [size_encode, size]
    exact (Nat.add_lt_add_left hj _).trans_le
      ((Nat.mul_succ v.width i).symm.le.trans (Nat.mul_le_mul_left _ hi))
  have e : (v.width*i+j)/v.width = i := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hj,Nat.zero_add]
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem b,Option.getD_some]
  simp only [encode,Array.getElem_ofFn,e,Nat.mul_add_mod,Nat.mod_eq_of_lt hj,bits]
  exact Nat.mod_mod _ _

def empty : Buffer := ⟨8,0,fun _ => 0⟩

end Buffer

/-- A single launch. Counts refer to logical items, not byte offsets.
The tape holds whole words. A zero length is allowed. -/
structure Invocation (arity : ℕ) where
  work : ℕ
  params : List UInt64
  inputs : Fin arity → Buffer
  width : ℕ
  count : ℕ
  tape : Buffer := .empty
  scratch : ℕ := 0

namespace Invocation
variable {a : ℕ} (p : Invocation a)

def blocks := min ((p.work+255)/256) (2^31-1)
def grid := UInt32.ofNat p.blocks
def step := p.blocks * 256

def call : Call a where
  launch := Grid.config p.grid
  params := p.params
  inputs := fun i => (p.inputs i).encode
  outputBytes := fun _ => p.width*p.count
  scratchBytes := p.scratch

def output (f : ℕ → ℕ) : Buffer := ⟨p.width,p.count,f⟩
def Fits := p.call.Fits p.tape.size
def Correct (art : Artifact) (f : ℕ → ℕ) (status : UInt32 := 0) :=
  p.call.Fits p.tape.encode.size ∧ ∃ prog, decodePtx art = some prog ∧
    p.call.Executes prog p.tape.encode (.single status (p.output f).encode) .interleaved

theorem blocks_lt : p.blocks < 2^31 := by unfold blocks; omega
theorem grid_eq : p.grid.toNat = p.blocks := by
  have := p.blocks_lt
  exact Nat.mod_eq_of_lt (show p.blocks < 2^32 by omega)

theorem step_pos (h : 0 < p.work) : 0 < p.step := by unfold step blocks; omega
theorem step_lt : p.step < 2^39 := by have := p.blocks_lt; unfold step; omega

abbrev Id := Threads (p.grid.toNat * 1 * 1)
def index (t : p.Id) := t.1.val * 256 + t.2.val

theorem index_lt (t : p.Id) : p.index t < p.step := by
  have h := t.1.isLt
  have := p.grid_eq
  have : t.2.val < 256 := t.2.isLt
  unfold index step
  omega

theorem injective : Function.Injective p.index := by
  intro t u e
  have : t.2.val < 256 := t.2.isLt
  have : u.2.val < 256 := u.2.isLt
  unfold index at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem covers {i : ℕ} (h : i < p.step) : ∃ t : p.Id, p.index t = i := by
  unfold step at h
  exact ⟨(⟨i/256,by rw [p.grid_eq];omega⟩,⟨i%256,by omega⟩),by simp [index];omega⟩

def start (t : p.Id) (ntt : Bool := false) :=
  point 0 [(0,t.1.val),(1,if ntt then t.2.val else 256),(2,if ntt then 256 else t.2.val),
           (3,p.blocks)]

end Invocation
end SigabaNeo.Lattices.GPU.Runtime
