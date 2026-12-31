import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Products

/-!
# Address arithmetic of the raw matrix views

The argument `transpose_rhs` in `raw_matrix_mul_kernel` is false. The
descriptor itself selects which byte strides to exchange. Reversing
the NTT slot uses the 64-bit unsigned stride `0 - sizeof(uint32_t)`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform

open Cslib Matrix SigabaNeo.Lattices.Trapdoor.MP12
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
noncomputable section

namespace View

inductive Op
  | direct
  | transpose
  | conjugate
deriving DecidableEq

/-- Address computed by `view`, `multiply` and `raw_matrix_cell` in bytes.
Unsigned additions and multiplications are evaluated modulo `2^64`. -/
def cell (a rows cols : ℕ) (op : Op) (poly s : ℕ) : ℕ :=
  let base := a + if op = .conjugate then 1023*4 else 0
  let rs := if op = .transpose then 4096 else cols*4096
  let cs := if op = .transpose then rows*4096 else 4096
  let ss := if op = .conjugate then 2^64-4 else 4
  let i := poly / cols
  let j := poly - i*cols
  (base + i*rs + j*cs + s*ss) % 2^64

def polyIndex (m n : ℕ) (op : Op) (i j : ℕ) :=
  if op = .transpose then j*m+i else i*n+j

def physical (op : Op) (s : Fin 1024) := if op = .conjugate then s.rev else s

variable {a m n p : ℕ}

theorem poly_lt (op : Op) (i : Fin m) (j : Fin n) :
    polyIndex m n op i j < m*n := by
  unfold polyIndex
  split
  · rw [Nat.mul_comm m n]
    exact (Nat.add_lt_add_left i.isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)
  · exact (Nat.add_lt_add_left j.isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)

/-- Every four-byte cell stays in the view, including the last byte. -/
theorem cell_eq (h : a + m*n*4096 ≤ 2^64) (op : Op) (i : Fin m) (j : Fin n) (s : Fin 1024) :
    let q := cell a m n op (i.val*n+j.val) s
    q = a + polyIndex m n op i j * 4096 + (physical op s).val * 4 ∧
      a ≤ q ∧ q+4 ≤ a + m*n*4096 := by
  have hr : (i.val*n+j.val) / n = i.val :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  have hc : i.val*n+j.val-i.val*n = j.val := by omega
  have hp := poly_lt op i j
  have hs := (physical op s).isLt
  suffices he : cell a m n op (i.val*n+j.val) s =
      a + polyIndex m n op i j * 4096 + (physical op s).val * 4 by
    exact ⟨he, by omega, by omega⟩
  have hl : a + polyIndex m n op i j * 4096 + (physical op s).val * 4 < 2^64 := by omega
  simp only [cell, hr, hc]
  cases op with
  | direct =>
    simp only [polyIndex, physical, reduceCtorEq, ↓reduceIte] at hl ⊢
    rw [Nat.add_zero, ← Nat.mul_assoc, Nat.add_assoc a, ← Nat.add_mul, Nat.mod_eq_of_lt hl]
  | transpose =>
    simp only [polyIndex, physical, reduceCtorEq, ↓reduceIte] at hl ⊢
    rw [show a + 0 + i.val*4096 + j.val*(m*4096) + s.val*4 =
      a + (j.val*m+i.val)*4096 + s.val*4 by ring, Nat.mod_eq_of_lt hl]
  | conjugate =>
    simp only [polyIndex, physical, reduceCtorEq, ↓reduceIte, Fin.val_rev] at hl ⊢
    rw [show a + 1023*4 + i.val*(n*4096) + j.val*4096 + s.val*(2^64-4) =
      a + (i.val*n+j.val)*4096 + (1024-(s.val+1))*4 + s.val*2^64 by
        rw [← Nat.mul_assoc, Nat.add_mul (i.val*n)]
        omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

/-- The launch has sixteen 64-thread coefficient tiles. Exactly one
thread in row zero stores each of the 1024 coefficients. -/
def writer : Fin 16 × Fin 64 ≃ Fin 1024 := finProdFinEquiv

theorem writer_index (u : Fin 16 × Fin 64) :
    (writer u).val = u.1.val * 64 + u.2.val := by
  change u.2.val + 64 * u.1.val = _
  omega

/-- A resident operand supplies each canonical 32-bit word at its address.
The matrix indices are logical indices. For a transposed descriptor the
polynomials are contiguous in the opposite order. -/
structure Resident [Fact p.Prime] (t : Table p) (read : ℕ → ℕ) (base : ℕ) (op : Op)
    (x : Fin m → Fin n → Negacyclic (ZMod p) 1024) : Prop where
  fits : base + m*n*4096 ≤ 2^64
  words : ∀ (i : Fin m) (j : Fin n) (s : Fin 1024),
    read (base + polyIndex m n op i.val j.val * 4096 + s.val*4) =
    (t.transform (x i j) s).val

def operand (op : Op) (x : Negacyclic (ZMod p) 1024) :=
  if op = .conjugate then Transform.conjugate x else x

variable [Fact p.Prime] {t : Table p} {read : ℕ → ℕ} {op : Op}
  {x : Fin m → Fin n → Negacyclic (ZMod p) 1024}

theorem Resident.load (h : Resident t read a op x) (i : Fin m) (j : Fin n) (s : Fin 1024) :
    (read (cell a m n op (i.val*n+j.val) s) : ZMod p) =
      t.atSlot s (operand op (x i j)) := by
  rw [(cell_eq h.fits op i j s).1, h.words, ZMod.natCast_zmod_val]
  unfold physical operand
  split
  · exact t.reversed _ _
  · rfl

/-- Word written by thread row zero, using the byte addresses supplied
to `raw_matrix_load` for both operands of each product. -/
def output (p : ℕ) [Fact p.Prime] (m k n : ℕ) (read : ℕ → ℕ) (a b : ℕ) (lhs rhs : Op)
    (i : Fin m) (j : Fin n) (u : Fin 16 × Fin 64) (extra : ZMod p) : ℕ :=
  let s := writer u
  (Table.inner (fun r : Fin k ↦ (read (cell a m k lhs (i.val*k+r.val) s) : ZMod p))
    (fun r ↦ (read (cell b k n rhs (r.val*n+j.val) s) : ZMod p)) extra).val

theorem output_eq {b k : ℕ} {rhs : Op} {left : Fin m → Fin k → Negacyclic (ZMod p) 1024}
    {right : Fin k → Fin n → Negacyclic (ZMod p) 1024}
    (hk : k ≤ 196) (hl : Resident t read a op left) (hr : Resident t read b rhs right)
    (i : Fin m) (j : Fin n) (u : Fin 16 × Fin 64) (extra : Negacyclic (ZMod p) 1024) :
    output p m k n read a b op rhs i j u (t.transform extra (writer u)) =
      (t.transform ((∑ r, operand op (left i r) * operand rhs (right r j)) + extra)
        (writer u)).val := by
  simp only [output, t.inner_eq hk, hl.load, hr.load, t.transform_at, map_sum, map_mul, map_add]

end View

end
end SigabaNeo.Lattices.GPU.Trapdoor.Transform
