import PE.ExpLUT.Practical.FastWords.Schur

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

structure Decomp (n : ℕ) where
  diag : Fin n → Q
  cols : MatC n

def eliminate : {n : ℕ} → MatC n → Decomp n
  | 0,_ => ⟨Fin.elim0, Fin.elim0⟩
  | _+1,X =>
    let r := eliminate (next X)
    ⟨Fin.cons (pivotQ X) r.diag, Fin.cons (vector X) (fun i => Fin.cons c0 (r.cols i))⟩

def AllSteps : {n : ℕ} → MatC n → Prop
  | 0,_ => True
  | _+1,X => StepOK X ∧ AllSteps (next X)

structure Matches (w : Decomp n) (f : LDL.Factors n) : Prop where
  diag : ∀ i, Rep (w.diag i) (f.D i)
  cols : ∀ i j, Rel (w.cols i j) (f.L i j)

variable {X : MatC n} {A : LDL.Mat n}

theorem factor_rel (h : Lower X A) (b : Budget A (LDL.factor 64 A)) (hd : RealDiag A) :
    AllSteps X ∧ Matches (eliminate X) (LDL.factor 64 A) := by
  induction n with
  | zero => exact ⟨trivial,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f,g⟩ := ih (next_rel h b hd) (budget_step b) (next_diag A)
    rw [AllSteps,eliminate,LDL.factor]
    refine ⟨⟨step_ok h b hd,f⟩,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · exact pivot_rel h
      · exact g.diag _
    · intro i j
      cases i using Fin.cases
      · exact vector_rel h b j
      · cases j using Fin.cases
        · exact rel0
        · exact g.cols _ _

/-- factorBlocks overwrites the diagonal with the square root and
scales only the entries strictly below it. -/
def post (w : Decomp n) (i j : Fin n) :=
  let t := (w.diag j).sqrt
  if i = j then realC t else (w.cols j i).scale t

theorem root_grid (z : ℝ) : quantize 64 (root 64 z) = root 64 z := by
  apply Fixed64.id
  exact ⟨↑(FixedPoint.isqrt ⌊z*(2^64)^2⌋₊),by simp [root,decode]⟩

set_option maxHeartbeats 240000 in
theorem post_rel (h : Lower X A) (b : PivotRange A (LDL.factor 64 A)) (hd : RealDiag A)
    (i j : Fin n) : Rel (post (eliminate X) i j)
      (LDL.scaled 64 ((LDL.factor 64 A).D j) ((LDL.factor 64 A).L j i)) := by
  have f := (factor_rel h (budget b) hd).2
  have ht := (f.diag j).sqrt ((budget b).pivots j).le
  rw [post,LDL.scaled]
  split
  · rename_i e
    subst i
    rw [(LDL.unit_lower 64 A).1 j,one_mul]
    have he (x : ℝ) : LDL.roundC 64 (root 64 x) = (root 64 x:ℂ) := by
      apply Complex.ext <;> simp [LDL.roundC,root_grid,Source.qzero]
    rw [he]
    exact real_rel ht
  · exact (f.cols _ _).scale ht ((b.scaling j i).1.trans (by norm_num))

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
