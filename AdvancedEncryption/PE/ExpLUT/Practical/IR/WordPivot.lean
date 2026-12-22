import PE.ExpLUT.Practical.IR.WordComplex

/-! Projection of the row-major lower triangle during the pivot sweep to the recursive PEIR factorization. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

/-- Diagonal imaginary parts have no semantic role. This also covers
lower-only physical layouts without a Hermitian upper triangle. -/
structure Tail (x : Square) (k : ℕ) {n : ℕ} (a : IntegerLDL.Mat n) : Prop where
  diag : ∀ i : Fin n, Scalar (x (k+i.val) (k+i.val)).re (a i i).re
  lower : ∀ i j : Fin n, j < i → Aligned (x (k+i.val) (k+j.val)) (a i j)

variable {x : Square} {k n : ℕ} {a : IntegerLDL.Mat (n+1)}

theorem Tail.pivot (h : Tail x k a) : Scalar (x k k).re (a 0 0).re :=
  h.diag 0

theorem Tail.column (h : Tail x k a) (i : Fin n) :
    Aligned (divided x k (k+i.succ.val)) (IntegerLDL.column 64 a i.succ) := by
  rw [IntegerLDL.column,Fin.cons_succ]
  exact (h.lower i.succ 0 (Fin.succ_pos _)).quotient h.pivot

def entry (a : IntegerLDL.Mat (n+1)) (i j : Fin n) :=
  let w := IntegerLDL.column 64 a
  IntegerLDL.sub (a i.succ j.succ)
    (IntegerLDL.times 64 (IntegerLDL.scale 64 (w i.succ) (a 0 0).re) (IntegerLDL.adj (w j.succ)))

theorem Tail.update (h : Tail x k a) (i j : Fin n) (lt : j < i) :
    Aligned (_root_.ExpLUT.LDL.rank x k (k+i.succ.val) (k+j.succ.val)) (entry a i j) :=
  (h.lower i.succ j.succ (Fin.succ_lt_succ_iff.mpr lt)).correct
    ((h.column i).scale h.pivot) (h.column j)

theorem Tail.diagonal (h : Tail x k a) (i : Fin n) :
    Scalar (_root_.ExpLUT.LDL.rank x k (k+i.succ.val) (k+i.succ.val)).re (entry a i i).re :=
  (h.diag i.succ).sub (((h.column i).scale h.pivot).product (h.column i).adj).re

theorem pos_succ (k : ℕ) (i : Fin n) : k+1+i.val = k+i.succ.val := by
  rw [Fin.val_succ]; omega

theorem Tail.next (h : Tail x k a) :
    Tail (afterPivot x k) (k+1) (IntegerLDL.trailing 64 a) := by
  constructor
  · intro i
    rw [pos_succ,afterPivot,ite_eq_right (by simp only [Fin.val_succ];omega),
      ite_eq_left (by simp only [Fin.val_succ];omega),IntegerLDL.trailing]
    simp only [ite_true]
    exact h.diagonal i
  · intro i j lt
    have lij : j.val < i.val := lt
    rw [pos_succ,pos_succ,afterPivot,ite_eq_right (by simp only [Fin.val_succ];omega),
      ite_eq_left (by simp only [Fin.val_succ];omega),IntegerLDL.trailing]
    simp only [ite_eq_right (show i ≠ j by omega),ite_eq_left lt,ite_eq_right
      (show k+i.succ.val ≠ k+j.succ.val by rw [Fin.val_succ,Fin.val_succ];omega)]
    exact h.update i j lt

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
