import PE.ExpLUT.Practical.IR.WordPair

/-! Transfer the range-verified limb pivot and the in-place Schur triangle to one physical PEIR column. -/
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

open FixedPoint FastTransform


/-- The lower triangle of a submatrix of the physical buffer,
paired to the actual bitwise limb implementation. -/
def Triangle (w : Square) (k : ℕ) {n : ℕ} (X : FastWords.MatC n) :=
  ∀ i j : Fin n, j ≤ i → Twins (w (k+i.val) (k+j.val)) (X i j)

variable {n k m : ℕ} {w : Square} {X : FastWords.MatC (n+1)}

theorem Triangle.coefficient (t : Triangle w k X) (i : Fin n) :
    Twins (divided w k (k+i.succ.val)) (FastWords.divided X i) :=
  (t i.succ 0 (Fin.zero_le _)).quot (t 0 0 le_rfl).re

theorem Triangle.rank (t : Triangle w k X) (i j : Fin n) (lt : j ≤ i) :
    Twins (_root_.ExpLUT.LDL.rank w k (k+i.succ.val) (k+j.succ.val)) (FastWords.rankOne X i j) :=
  (t i.succ j.succ (Fin.succ_le_succ_iff.mpr lt)).correct
    ((t.coefficient i).scale (t 0 0 le_rfl).re) (t.coefficient j)

theorem Triangle.next (t : Triangle w k X) :
    Triangle (afterPivot w k) (k+1) (FastWords.trailing X) := by
  intro i j lt
  rw [pos_succ,pos_succ,afterPivot,ite_eq_right (by simp only [Fin.val_succ];omega),
    ite_eq_left (by simp only [Fin.val_succ];omega),FastWords.trailing]
  have eq : k+i.succ.val = k+j.succ.val ↔ i = j := by simp [Fin.ext_iff]
  simp only [eq]
  split
  · exact (t.rank i j lt).real
  · exact t.rank i j lt

theorem shifted_index (e : k+(n+1) = m) {r : ℕ} (lo : k < r) (hi : r < m) :
    ∃ i : Fin n, r = k+i.succ.val := by
  refine ⟨⟨r-(k+1),by omega⟩,?_⟩
  simp only [Fin.val_succ]
  omega

theorem Triangle.pivot (t : Triangle w k X) (e : k+(n+1) = m) (h : FastWords.loopOK X) :
    PivotOK m k w := by
  rw [FastWords.loopOK] at h
  refine ⟨(t 0 0 le_rfl).re.positive h.1,?_,?_⟩
  · intro i lo hi
    obtain ⟨i,rfl⟩ := shifted_index e lo hi
    exact (t.coefficient i).valid (h.2.1 i)
  · intro r lo hi u low le
    obtain ⟨i,rfl⟩ := shifted_index e lo hi
    obtain ⟨j,rfl⟩ := shifted_index e low (lt_of_le_of_lt le hi)
    have ge : j ≤ i := by
      simp only [Fin.val_succ] at le
      exact Fin.le_def.mpr (by omega)
    exact (t.rank i j ge).valid (h.2.2.1 i j ge)

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
