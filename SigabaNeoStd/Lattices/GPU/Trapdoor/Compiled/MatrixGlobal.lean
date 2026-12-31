import SigabaNeoStd.GPU.PTX.Coop.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixView

/-!
# Heap buffers of the matrix product launch

`raw_matrix_mul_kernel` reaches every matrix word through a generic address
computed from a limb view. The launch has one block per cluster and declares no
global variable, so a generic address in the heap range resolves to the bytes
of the allocation that holds the matrix.

A limb of an `m` by `n` matrix is a buffer of `m*n*1024` words of four bytes.
`index` gives the word that a view reaches for row `i`, column `j` and word `k`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-! ## The word that a view reaches -/

/-- The position in the buffer of word `k` of the cell in row `i` and column `j`.
A transposed view exchanges the cell coordinates and a conjugated view reverses
the words of a cell. -/
def index (m n : ℕ) (op : Transform.View.Op) (i j k : ℕ) : ℕ :=
  Transform.View.polyIndex m n op i j * 1024 + (if op = .conjugate then 1023-k else k)

variable {m n : ℕ}

/-- A direct view stores the cells in row-major order. -/
theorem index_direct (m n i j k : ℕ) : index m n .direct i j k = (i*n+j)*1024+k := by
  simp [index, Transform.View.polyIndex]

/-- A transposed view stores the cells in column-major order. -/
theorem index_transpose (m n i j k : ℕ) : index m n .transpose i j k = (j*m+i)*1024+k := by
  simp [index, Transform.View.polyIndex]

/-- A conjugated view reverses the words of a row-major cell. -/
theorem index_conjugate (m n i j k : ℕ) :
    index m n .conjugate i j k = (i*n+j)*1024+(1023-k) := by
  simp [index, Transform.View.polyIndex]

/-- The word lies in the buffer of `m*n*1024` words. -/
theorem index_lt (op : Transform.View.Op) (i : Fin m) (j : Fin n) (k : Fin 1024) :
    index m n op i j k < m*n*1024 := by
  have hp := Transform.View.poly_lt op i j
  have hk := k.isLt
  unfold index
  generalize Transform.View.polyIndex m n op i j = p at hp ⊢
  split <;> omega

/-- The four bytes of the word lie in the `m*n*4096` bytes of the buffer. -/
theorem index_bound (op : Transform.View.Op) (i : Fin m) (j : Fin n) (k : Fin 1024) :
    4 * index m n op i j k + 4 ≤ m*n*4096 := by
  have := index_lt op i j k
  omega

/-- The address that the kernel computes from a view is the address of the word. -/
theorem atCell_eq {a : ℕ} (fit : a + m*n*4096 ≤ 2^64) (op : Transform.View.Op) (i : Fin m)
    (j : Fin n) (k : Fin 1024) :
    (Parameters.view a m n op).atCell i j k = a + 4 * index m n op i j k := by
  have hk := k.isLt
  rw [Parameters.view_atCell fit, index, Transform.View.physical]
  generalize Transform.View.polyIndex m n op i j = p
  split
  · rw [Fin.val_rev]
    omega
  · omega

/-! ## Resolution of a generic address -/

variable {rows inner cols count : ℕ} {acc : Bool} {left right dst add : ℕ}
  {heap : List Alloc} {R : WriteSet} {M N : Mem} {b : Buffer} {v : ℕ}

theorem no_globals : (raw_matrix_mul_kernel.vars 0).vars.filter (·.space == .global) = [] := by
  rfl

theorem unified (t : Id rows cols count) :
    Coop.Unified ((machine rows inner cols count acc left right dst add heap).env t) :=
  Coop.unified (ℓ := launch rows inner cols count acc left right dst add heap)
    (d := raw_matrix_mul_kernel) rfl t.1.val t.2.val

/-- A buffer that fits an admitted heap ends inside the address space. -/
theorem fit {size : ℕ} (hp : b.Fits heap size)
    (ha : (launch rows inner cols count acc left right dst add heap).Admits raw_matrix_mul_kernel) :
    b.addr + size ≤ 2^64 := by
  obtain ⟨_,a,h,e,h'⟩ := hp
  have hmax := ha.2.2.2.2.1 a (List.mem_of_getElem? h)
  omega

/-- The generic address of a matrix word resolves to its four allocation bytes. -/
theorem generic (hp : b.Fits heap (m*n*4096))
    (ha : (launch rows inner cols count acc left right dst add heap).Admits raw_matrix_mul_kernel)
    (hb : ptxHeapBase ≤ b.addr) (op : Transform.View.Op) (i : Fin m) (j : Fin n)
    (k : Fin 1024) (t : Id rows cols count) :
    ((machine rows inner cols count acc left right dst add heap).env t).elems .generic 4 1
        ((Parameters.view b.addr m n op).atCell i j k) =
      some [(List.range 4).map fun x =>
        .heap b.slot (b.offset + 4 * index m n op i j k + x)] := by
  have bound := index_bound op i j k
  rw [atCell_eq (fit hp ha), (unified t).elems (by omega)]
  obtain ⟨hal,a,h,e,h'⟩ := hp
  have al : (a.base + (b.offset + 4 * index m n op i j k)) % 4 = 0 := by omega
  rw [← e, Nat.add_assoc]
  exact globalOfNoGlobals (ℓ := launch rows inner cols count acc left right dst add heap)
    no_globals ha _ _ h (by omega) al (by omega)

/-! ## Loads and stores of a matrix word -/

/-- Generic load of the word that a view reaches, in any memory that holds it. -/
theorem genericLoad (hp : b.Fits heap (m*n*4096))
    (ha : (launch rows inner cols count acc left right dst add heap).Admits raw_matrix_mul_kernel)
    (hb : ptxHeapBase ≤ b.addr) (op : Transform.View.Op) (i : Fin m) (j : Fin n)
    (k : Fin 1024) (t : Id rows cols count)
    (hr : ∀ l, b.field 4 (index m n op i j k) l → R l)
    (hv : b.initialized M 4 (index m n op i j k) v) :
    Load ((machine rows inner cols count acc left right dst add heap).env t) R M .generic 4
      ((Parameters.view b.addr m n op).atCell i j k) v :=
  Load.of_map (generic hp ha hb op i j k t) (fun x hx => hr _ ⟨x,hx,rfl⟩) hv.1 hv.2

/-- Generic store of the word that a view reaches. The write set is the field of
the word and the memory after the store is arbitrary outside it. -/
theorem genericStore (hp : b.Fits heap (m*n*4096))
    (ha : (launch rows inner cols count acc left right dst add heap).Admits raw_matrix_mul_kernel)
    (hb : ptxHeapBase ≤ b.addr) (op : Transform.View.Op) (i : Fin m) (j : Fin n)
    (k : Fin 1024) (t : Id rows cols count)
    (hv : b.initialized N 4 (index m n op i j k) v) :
    Store ((machine rows inner cols count acc left right dst add heap).env t) N .generic 4
      ((Parameters.view b.addr m n op).atCell i j k) v (b.field 4 (index m n op i j k)) := by
  refine Store.of_map (generic hp ha hb op i j k t) ?_ (fun _ => Iff.rfl) ?_
  · intro x y e
    exact Nat.add_left_cancel (Loc.heap.inj e).2
  · rw [Nat.mod_eq_of_lt hv.1]
    exact hv.2

/-- Generic store through a direct view, at the row-major word of the cell. -/
theorem directStore (hp : b.Fits heap (m*n*4096))
    (ha : (launch rows inner cols count acc left right dst add heap).Admits raw_matrix_mul_kernel)
    (hb : ptxHeapBase ≤ b.addr) (i : Fin m) (j : Fin n) (k : Fin 1024) (t : Id rows cols count)
    (hv : b.initialized N 4 ((i*n+j)*1024+k) v) :
    Store ((machine rows inner cols count acc left right dst add heap).env t) N .generic 4
      ((Parameters.view b.addr m n .direct).atCell i j k) v (b.field 4 ((i*n+j)*1024+k)) := by
  rw [← index_direct m n i j k] at hv ⊢
  exact genericStore hp ha hb .direct i j k t hv

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
