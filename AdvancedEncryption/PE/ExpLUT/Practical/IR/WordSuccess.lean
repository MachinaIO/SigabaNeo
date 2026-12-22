import PE.ExpLUT.Practical.IR.WordTriangle

/-! A pivot-range certificate supplies termination and success of the actual PEIR sweep and the following root pass. -/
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


variable {n k m : ℕ} {w : Square} {X : FastWords.MatC n}

theorem Triangle.sweep (t : Triangle (pivots w k) k X) (e : k+n = m)
    (h : FastWords.loopOK X) :
    (∀ i, k ≤ i → i < m → PivotOK m i (pivots w i)) ∧
    Triangle (pivots w m) k (FastWords.inPlace X) := by
  induction n generalizing k with
  | zero => exact ⟨fun _ _ _ => by omega,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have hk : k < m := by omega
    have cur := t.pivot e h
    rw [FastWords.loopOK] at h
    obtain ⟨p,r⟩ := ih (k:=k+1) (X:=FastWords.trailing X) t.next (by omega : k+1+n = m) h.2.2.2
    constructor
    · intro i le hi
      rcases le.eq_or_lt with eq|lt
      · subst i; exact cur
      exact p i lt hi
    intro i j le
    rw [FastWords.inPlace]
    cases i using Fin.cases with
    | zero =>
      have u : j = 0 := le_antisymm le (Fin.zero_le _)
      subst j
      simpa only [Fin.cons_zero,Fin.val_zero,Nat.add_zero,freeze_diag hk] using t 0 0 le_rfl
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_succ,Fin.cons_zero,Fin.val_zero,Nat.add_zero]
        rw [freeze_below hk (by simp only [Fin.val_succ];omega)]
        exact t.coefficient i
      | succ j =>
        simpa only [pos_succ,Fin.cons_succ] using r i j (Fin.succ_le_succ_iff.mp le)

theorem Triangle.scaled (t : Triangle (pivots w n) 0 (FastWords.inPlace X))
    (diag : ∀ j, ((FastWords.eliminate X).diag j).positive)
    (scale : ∀ i j, (FastWords.post (FastWords.eliminate X) i j).valid)
    (k : ℕ) (hk : k < n) : ScaleOK n k (pivots w n) := by
  intro r lt hi
  let i : Fin n := ⟨r,hi⟩
  let j : Fin n := ⟨k,hk⟩
  have gt : j < i := lt
  have pivot := diag j
  rw [← FastWords.diagonal_loop] at pivot
  have ok := scale i j
  rw [← FastWords.factor_loop,FastWords.factorLoop] at ok
  rw [ite_eq_right gt.ne'] at ok
  have d := (t j j le_rfl).re.sqrt pivot
  have b := t i j gt.le
  simp only [Nat.zero_add] at b d
  rw [scaledAt,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact (b.scale d).valid ok

theorem Triangle.success (t : Triangle w 0 X) {a : LDL.Mat n}
    (h : FastWords.Lower X a) (g : PivotRange a (LDL.factor 64 a)) (diag : FastWords.RealDiag a) :
    Success n w := by
  have f := FastWords.factor_rel h (FastWords.budget g) diag
  obtain ⟨e,y⟩ := Triangle.sweep (w:=w) (k:=0) t (Nat.zero_add n) (FastWords.loop_ok f.1)
  exact ⟨fun i => e i (Nat.zero_le _),
    y.scaled (fun j => (f.2.diag j).pos ((FastWords.budget g).pivots j))
      (fun i j => (FastWords.post_rel h g diag i j).valid)⟩

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
