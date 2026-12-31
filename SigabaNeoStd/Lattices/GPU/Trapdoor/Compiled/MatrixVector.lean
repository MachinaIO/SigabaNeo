import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixBatch

/-!
# Matrix by vector products of the raw product launch

A launch of `raw_matrix_mul_kernel` with one column and one limb multiplies a view of a
matrix by a vector over the primary prime. The left operand may be a direct, transposed
or conjugated view. The statement reads the actual words of both operands as field
elements and returns every word of the product as `Table.inner`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Transform

/-- A product of a view of a `rows` by `inner` matrix with a vector of `inner` cells. -/
structure Vector (rows inner : ℕ) where
  op : View.Op
  left : Port
  right : Port
  dst : Port
  heap : List Alloc

namespace Vector

variable {m n : ℕ}

/-- The launch with one column, one limb and no addend. -/
def batch (b : Vector m n) : Batch m n 1 1 where
  op := b.op
  opR := .direct
  acc := false
  left := b.left
  right := b.right
  dst := b.dst
  add := ⟨0,fun _ => ⟨0,0,0⟩⟩
  heap := b.heap

abbrev job (b : Vector m n) : Job := b.batch.job

abbrev Ready (b : Vector m n) := b.batch.Ready

private def only (v : ZMod 2013265921) (z : Fin 1) : ZMod (prime z.val) :=
  Fin.cases (motive := fun z : Fin 1 => ZMod (prime z.val)) v Fin.elim0 z

/-- The launch stores the product of the actual matrix and vector words. -/
theorem execute (b : Vector m n) (h : b.Ready)
    (x : Fin m → Fin n → Fin 1024 → ZMod 2013265921)
    (y : Fin n → Fin 1024 → ZMod 2013265921)
    (hx : ∀ (i : Fin m) (j : Fin n) (k : Fin 1024),
      (b.left.buf 0).initialized b.job.prog.init 4 (Product.index m n b.op i.val j.val k.val)
        (x i j k).val)
    (hy : ∀ (j : Fin n) (k : Fin 1024),
      (b.right.buf 0).initialized b.job.prog.init 4 (j.val*1024+k.val) (y j k).val) :
    Maximum.Executes b.job.prog b.job.visible (fun s => ∀ i : Fin m, ∀ k : Fin 1024,
      (b.dst.buf 0).initialized s.mem 4 (i.val*1024+k.val)
        (Transform.Table.inner (fun j => x i j k) (fun j => y j k) 0).val) := by
  refine (b.batch.execute h (fun z i j k => only (x i j k) z)
    (fun z j _ k => only (y j k) z) (fun _ _ _ _ => 0) ?_ ?_ (fun a => nomatch a)).map ?_
  · intro z i j k
    obtain rfl : z = 0 := Subsingleton.elim _ _
    exact hx i j k
  · intro z j c k
    obtain rfl : z = 0 := Subsingleton.elim _ _
    obtain rfl : c = 0 := Subsingleton.elim _ _
    change (b.right.buf 0).initialized _ 4 (index n 1 .direct j.val 0 k.val) (y j k).val
    rw [index_direct]
    simpa only [Fin.val_zero, Nat.mul_one, Nat.add_zero] using hy j k
  · intro s ok i k
    have out := ok 0 i 0 k
    simp only [Fin.val_zero, Nat.mul_one, Nat.add_zero] at out
    exact out

end Vector

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
