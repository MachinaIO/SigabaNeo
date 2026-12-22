import PE.ExpLUT.Practical.CircuitUniformTruncation

/-! Propagation of fixed point widths through an arbitrary Schur step.
The charged column sizes may vary from pivot to pivot. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Precision
open FixedPoint ExpLUTSaved.KeyNet
open ExpLUTSaved.Net ExpLUTSaved.RingNet ExpLUTSaved.EncNet
open SpectralSampler PreimageSampling FinitePE BlockSampler
open scoped ComplexConjugate
variable {n m k h b s : ℕ} {p : Params} {P : Profile p} {f : BlockSampler.Factors}

variable {S : Type} {G : Ctx S} {A : S → LDL.Mat (n+1)}

def stepCost (k b : ℕ) :=
  0+((0+0+scaleC (divWidth k) k)+0+timesC k b)+addC k (k+b+1)
theorem narrow (w : Matrix (n+1) k G A)
    (l : Vec (n+1) (C (divWidth k)) G (fun t => LDL.column 64 (A t))) (i : Fin n) :
    CP G (0+0+scaleC (divWidth k) k) k (fun t =>
      LDL.roundC 64 (LDL.column 64 (A t) i.succ * (LDL.pivot (A t) : ℂ))) := by
  intro D e
  obtain ⟨_,a,b⟩ := cScale (cv (l i.succ)) (rv (w 0 0).1) D e
  exact ⟨_,a,b.narrow fun t => (col _ _).trans (complexWidth (w _ _) t)⟩

theorem trail (w : Matrix (n+1) k G A)
    (l : Vec (n+1) (C (divWidth k)) G (fun t => LDL.column 64 (A t)))
    (a : ∀ t (i : Fin n), height (LDL.column 64 (A t) i.succ) ≤ b) (i j : Fin n) :
    CP G (stepCost k b) (k+b+2) (fun t => LDL.trailing 64 (A t) i j) := by
  rw [show k+b+2 = max k (k+b+1)+1 by omega]
  let M (t : S) (i j : Fin n) := A t i.succ j.succ -
    LDL.update 64 (LDL.pivot (A t)) (LDL.column 64 (A t) i.succ)
      (LDL.column 64 (A t) j.succ)
  have plan (r s : Fin n) : CP G (stepCost k b) (max k (k+b+1)+1) (fun t => M t r s) :=
    cSub (cv (w r.succ s.succ))
      (cTimes (narrow w l r) (adjC (cv ((l s.succ).narrow (fun t => a t s)))))
  by_cases h : i = j
  · simp only [LDL.trailing,LDL.mirror,ite_eq_left h]
    exact diagC (plan i j)
  by_cases g : j < i
  · simp only [LDL.trailing,LDL.mirror,ite_eq_right h,ite_eq_left g]
    exact plan i j
  simp only [LDL.trailing,LDL.mirror,ite_eq_right h,ite_eq_right g]
  exact adjC (plan j i)

def StableColumns (h : ℕ) (A : LDL.Mat n) :=
  ∀ i j, height ((LDL.factor 64 A).L i j) ≤ h

theorem next {A : LDL.Mat (n+1)} (e : StableColumns h A) :
    StableColumns h (LDL.trailing 64 A) := by
  intro i j
  simpa only [LDL.factor,LDL.prepend,Fin.cons_succ] using e i.succ j.succ

theorem head {A : LDL.Mat (n+1)} (e : StableColumns h A) (i : Fin n) :
    height (LDL.column 64 A i.succ) ≤ h := by
  simpa only [LDL.factor,LDL.prepend,Fin.cons_zero] using e 0 i.succ

end Precision
end ExpLUTSaved.Uniform
