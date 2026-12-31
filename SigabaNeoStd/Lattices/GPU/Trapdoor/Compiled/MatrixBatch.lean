import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixGrid

/-!
# Matrix products of the raw product launch over actual words

A launch of `raw_matrix_mul_kernel` multiplies a view of a matrix by a view of another
matrix in every limb and optionally adds the old contents of a third matrix. Either
operand may be a direct, transposed or conjugated view. The statement reads the actual
words of the operands as field elements of the prime of their limb and returns every
word of the result as `Table.inner`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Transform

/-- A product of a view of a `rows` by `inner` matrix with a view of an `inner` by `cols`
matrix in `count` limbs. -/
structure Batch (rows inner cols count : ℕ) where
  op : View.Op
  opR : View.Op
  acc : Bool
  left : Port
  right : Port
  dst : Port
  add : Port
  heap : List Alloc

namespace Batch

variable {m n c q : ℕ}

/-- The launch of the product. -/
def job (b : Batch m n c q) : Job where
  rows := m
  inner := n
  cols := c
  count := q
  acc := b.acc
  lhs := b.op
  rhs := b.opR
  left := b.left
  right := b.right
  dst := b.dst
  add := b.add
  heap := b.heap

/-- Everything that the launch requires except the words of the operands. -/
structure Ready (b : Batch m n c q) : Prop where
  admit : b.job.config.Admits raw_matrix_mul_kernel
  inner_le : n ≤ 196
  cols_pos : 0 < c
  cols_lt : c < 2^32
  rows_lt : m < 2^64
  leftSize : m*n ≤ 2^32
  rightSize : n*c ≤ 2^32
  count_le : q ≤ 2
  left : b.left.Valid b.heap m n q b.op
  right : b.right.Valid b.heap n c q b.opR
  dst : b.dst.Valid b.heap m c q .direct
  add : b.acc → b.add.Valid b.heap m c q .direct
  modulus : ∀ z < q, bits b.dst.packed (8*(48*z+40)) 64 = prime z
  separate : b.job.Separate

/-- The canonical words of a matrix of field elements, zero outside its limbs and cells. -/
private def cells {r s : ℕ} (x : ∀ z : Fin q, Fin r → Fin s → Fin 1024 → ZMod (prime z.val)) :
    Cells := fun z i j k =>
  if h : z < q ∧ i < r ∧ j < s ∧ k < 1024 then
    (x ⟨z,h.1⟩ ⟨i,h.2.1⟩ ⟨j,h.2.2.1⟩ ⟨k,h.2.2.2⟩).val else 0

private theorem cells_eq {r s : ℕ} (x : ∀ z : Fin q, Fin r → Fin s → Fin 1024 → ZMod (prime z.val))
    (z : Fin q) (i : Fin r) (j : Fin s) (k : Fin 1024) :
    cells x z.val i.val j.val k.val = (x z i j k).val :=
  dite_eq_left_of_eq_true (eq_true ⟨z.isLt,i.isLt,j.isLt,k.isLt⟩)

/-- The launch stores the product of the actual words plus the optional addend. -/
theorem execute (b : Batch m n c q) (h : b.Ready)
    (x : ∀ z : Fin q, Fin m → Fin n → Fin 1024 → ZMod (prime z.val))
    (y : ∀ z : Fin q, Fin n → Fin c → Fin 1024 → ZMod (prime z.val))
    (a : ∀ z : Fin q, Fin m → Fin c → Fin 1024 → ZMod (prime z.val))
    (hx : ∀ (z : Fin q) (i : Fin m) (u : Fin n) (k : Fin 1024),
      (b.left.buf z).initialized b.job.prog.init 4 (Product.index m n b.op i.val u.val k.val)
        (x z i u k).val)
    (hy : ∀ (z : Fin q) (u : Fin n) (j : Fin c) (k : Fin 1024),
      (b.right.buf z).initialized b.job.prog.init 4 (Product.index n c b.opR u.val j.val k.val)
        (y z u j k).val)
    (ha : b.acc → ∀ (z : Fin q) (i : Fin m) (j : Fin c) (k : Fin 1024),
      (b.add.buf z).initialized b.job.prog.init 4 ((i.val*c+j.val)*1024+k.val) (a z i j k).val) :
    Maximum.Executes b.job.prog b.job.visible
      (fun s => ∀ (z : Fin q) (i : Fin m) (j : Fin c) (k : Fin 1024),
        (b.dst.buf z).initialized s.mem 4 ((i.val*c+j.val)*1024+k.val)
          (Transform.Table.inner (fun u => x z i u k) (fun u => y z u j k)
            (if b.acc then a z i j k else 0)).val) := by
  let v : Values := ⟨cells x,cells y,cells a⟩
  have input : b.job.Input v :=
    { admit := h.admit
      inner_le := h.inner_le
      cols_pos := h.cols_pos
      cols_lt := h.cols_lt
      rows_lt := h.rows_lt
      leftSize := h.leftSize
      rightSize := h.rightSize
      count_le := h.count_le
      left := h.left
      right := h.right
      dst := h.dst
      add := h.add
      modulus := h.modulus
      x := fun z hz i hi j hj k hk => by
        rw [show v.x z i j k = _ from cells_eq x ⟨z,hz⟩ ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩]
        exact ⟨ZMod.val_lt _,hx ⟨z,hz⟩ ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩⟩
      y := fun z hz i hi j hj k hk => by
        rw [show v.y z i j k = _ from cells_eq y ⟨z,hz⟩ ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩]
        exact ⟨ZMod.val_lt _,hy ⟨z,hz⟩ ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩⟩
      vadd := fun on z hz i hi j hj k hk => by
        rw [show v.v z i j k = _ from cells_eq a ⟨z,hz⟩ ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩,index_direct]
        exact ⟨ZMod.val_lt _,ha on ⟨z,hz⟩ ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩⟩ }
  refine (Job.execute input h.separate).map fun s ok z i j k => ?_
  have out : (b.dst.buf z).initialized s.mem 4 ((i.val*c+j.val)*1024+k.val)
      (b.job.answer v z i j k) :=
    Job.output h.separate ok z i j k (Job.answer_lt b.job v z i j k)
  have e : b.job.answer v z i j k = (Transform.Table.inner (fun u => x z i u k)
      (fun u => y z u j k) (if b.acc then a z i j k else 0)).val := by
    have xs : b.job.xs v z i k = fun u : Fin n => (x z i u k).val :=
      funext fun u => cells_eq x z i u k
    have ys : b.job.ys v z j k = fun u : Fin n => (y z u j k).val :=
      funext fun u => cells_eq y z u j k
    have vs : (if b.job.acc then v.v z i j k else 0) =
        (if b.acc then a z i j k else 0 : ZMod (prime z.val)).val := by
      change (if b.acc then _ else _) = _
      split
      · exact cells_eq a z i j k
      · exact (ZMod.val_zero).symm
    unfold Job.answer
    rw [xs,ys,vs]
    exact result_inner (Job.table z) h.inner_le _ _ _
  rw [e] at out
  exact out

end Batch

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
