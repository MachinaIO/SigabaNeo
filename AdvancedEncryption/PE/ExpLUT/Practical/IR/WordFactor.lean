import PE.ExpLUT.Practical.IR.WordPivot

/-! All columns of the integer recursion, including the implicit unit diagonal, survive the physical Schur-update schedule. -/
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

structure Columns (x : Square) (k : ℕ) {n : ℕ} (F : IntegerLDL.Factors n) : Prop where
  diag : ∀ i : Fin n, Scalar (x (k+i.val) (k+i.val)).re (F.D i)
  below : ∀ i j : Fin n, i < j → Aligned (x (k+j.val) (k+i.val)) (F.L i j)
  unit : ∀ i, F.L i i = ⟨2^64,0⟩
  above : ∀ i j, j < i → F.L i j = ⟨0,0⟩

variable {x : Square} {m n k : ℕ} {a : IntegerLDL.Mat n}

theorem freeze_diag (hk : k < m) :
    pivots x m k k = pivots x k k k := by
  rw [frozen (Nat.lt_succ_self k) hk,pivots,afterPivot]
  simp

theorem freeze_below {r : ℕ} (hk : k < m) (hr : k < r) :
    pivots x m r k = divided (pivots x k) k r := by
  rw [frozen (Nat.lt_succ_self k) hk,pivots,afterPivot,ite_eq_left ⟨hr,rfl⟩]

theorem Tail.factor (e : k+n = m) (h : Tail (pivots x k) k a) :
    Columns (pivots x m) k (IntegerLDL.factor 64 a) := by
  induction n generalizing k with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have hk : k < m := by omega
    have t := ih (k:=k+1) (a:=IntegerLDL.trailing 64 a) (by omega) h.next
    rw [IntegerLDL.factor]
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero,Fin.val_zero,Nat.add_zero,freeze_diag hk] using h.pivot
      | succ i => simpa only [pos_succ,Fin.cons_succ] using t.diag i
    · intro i j lt
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact False.elim (lt_irrefl _ lt)
        | succ j =>
          simp only [Fin.cons_zero,Fin.val_zero,Nat.add_zero]
          rw [freeze_below hk (by rw [Fin.val_succ]; omega)]
          exact h.column j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (Fin.not_lt_zero _ lt)
        | succ j =>
          simpa only [pos_succ,Fin.cons_succ] using t.below i j (Fin.succ_lt_succ_iff.mp lt)
    · intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero,IntegerLDL.column]
      | succ i => simpa only [Fin.cons_succ] using t.unit i
    · intro i j lt
      cases i using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero _ lt)
      | succ i =>
        cases j using Fin.cases with
        | zero => simp only [Fin.cons_succ,Fin.cons_zero]
        | succ j => simpa only [Fin.cons_succ] using t.above i j (Fin.succ_lt_succ_iff.mp lt)

theorem Tail.eliminate (h : Tail x 0 a) (plan : ExpLUTIR.Micro.Elimination n) :
    Columns (pivots x n) 0 (Sampler.eliminate 64 plan a) := by
  rw [Sampler.eliminate_eq]
  exact Tail.factor (k:=0) (Nat.zero_add _) h

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
