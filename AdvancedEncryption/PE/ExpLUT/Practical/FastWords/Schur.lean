import PE.ExpLUT.Practical.FastWords.Budget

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

abbrev MatC (n : ℕ) := Fin n → Fin n → C

/-- Upper entries are never read. -/
def Lower (X : MatC n) (A : LDL.Mat n) := ∀ i j, j ≤ i → Rel (X i j) (A i j)

def pivotQ (X : MatC (n+1)) := (X 0 0).re

def vector (X : MatC (n+1)) : Fin (n+1) → C :=
  Fin.cons c1 (fun i => (X i.succ 0).over (pivotQ X))

def body (X : MatC (n+1)) (i j : Fin n) :=
  let v := (vector X i.succ).scale (pivotQ X)
  (X i.succ j.succ).minus (v.times (vector X j.succ).star)

def next (X : MatC (n+1)) : MatC n :=
  fun i j => if i = j then realC (body X i j).re else body X i j

def StepOK (X : MatC (n+1)) : Prop :=
  (pivotQ X).positive ∧ (∀ i, (vector X i).valid) ∧
  (∀ i j, j ≤ i → (body X i j).valid)

variable {X : MatC (n+1)} {A : LDL.Mat (n+1)}

theorem pivot_rel (h : Lower X A) : Rep (pivotQ X) (LDL.pivot A) :=
  (h 0 0 le_rfl).re

theorem positive_d (b : Budget A (LDL.factor 64 A)) : 0 < LDL.pivot A := by
  simpa [LDL.factor,LDL.prepend] using b.pivots 0

theorem vector_rel (h : Lower X A) (b : Budget A (LDL.factor 64 A)) (i : Fin (n+1)) :
    Rel (vector X i) (LDL.column 64 A i) := by
  cases i using Fin.cases
  · exact rel1
  · rename_i i
    have hb := b.column 0 i.succ
    simp only [LDL.factor,LDL.prepend,Fin.cons_zero,LDL.column,Fin.cons_succ] at hb
    exact (h _ 0 (Fin.zero_le _)).over (pivot_rel h) (positive_d b).ne' hb

def updateAt (A : LDL.Mat (n+1)) (i j : Fin n) :=
  LDL.update 64 (LDL.pivot A) (LDL.column 64 A i.succ) (LDL.column 64 A j.succ)

theorem update_rel (h : Lower X A) (b : Budget A (LDL.factor 64 A)) (i j : Fin n) :
    Rel (((vector X i.succ).scale (pivotQ X)).times (vector X j.succ).star) (updateAt A i j) ∧
    ‖updateAt A i j‖ < 2^64 := by
  have he := b.products 0 i.succ j.succ
  simp only [changeAt,LDL.factor,LDL.prepend,Fin.cons_zero] at he
  obtain ⟨hu,hv,ht⟩ := he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hu
  exact ⟨((vector_rel h b _).scale (pivot_rel h) hu).times
    (vector_rel h b _).star (by rw [Complex.norm_conj];exact hv) ht,ht⟩

theorem cell_one (b : Budget A (LDL.factor 64 A)) {i j : Fin n} (hj : j ≤ i) :
    Cell i j (A i.succ j.succ - updateAt A i j) := by
  simpa [Cell,updateAt,changeAt,LDL.factor,LDL.prepend] using
    b.sums i.succ j.succ (Fin.succ_le_succ_iff.mpr hj) {0}

def RealDiag (A : LDL.Mat n) := ∀ i, (A i i).im = 0

theorem rel_diag {x y : C} {a b : ℂ} (r : Rel x a) (u : Rel y b) (t : ‖b‖ < 2^64)
    (hc : |(a-b).re| < 2^64) (hd : a.im = 0) : Rel (x.minus y) (a-b) := by
  refine ⟨r.re.minus u.re hc,r.im.minus u.im ?_⟩
  rw [hd,zero_sub,abs_neg]
  exact (Complex.abs_im_le_norm _).trans_lt t

set_option maxHeartbeats 160000 in
theorem body_rel (h : Lower X A) (b : Budget A (LDL.factor 64 A)) (d : RealDiag A)
    {i j : Fin n} (hj : j ≤ i) :
    Rel (body X i j) (A i.succ j.succ - updateAt A i j) := by
  obtain ⟨u,t⟩ := update_rel h b i j
  have r := h i.succ j.succ (Fin.succ_le_succ_iff.mpr hj)
  have hc := cell_one b hj
  unfold Cell at hc
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl] at hc
    exact rel_diag r u t hc (d _)
  rw [ite_eq_right eq] at hc
  exact r.minus u hc

theorem step_ok (h : Lower X A) (b : Budget A (LDL.factor 64 A)) (d : RealDiag A) :
    StepOK X :=
  ⟨(pivot_rel h).pos (positive_d b),fun i => (vector_rel h b i).valid,
    fun _ _ hj => (body_rel h b d hj).valid⟩

theorem real_part {x : C} {z : ℂ} (r : Rel x z) : Rel (realC x.re) z.re := real_rel r.re

set_option maxHeartbeats 160000 in
theorem next_rel (h : Lower X A) (b : Budget A (LDL.factor 64 A)) (d : RealDiag A) :
    Lower (next X) (LDL.trailing 64 A) := by
  intro i j hj
  have u := body_rel h b d hj
  unfold next LDL.trailing LDL.mirror
  rcases hj.eq_or_lt with eq|lt
  · subst j
    simp only [ite_true]
    exact real_part u
  · simp only [ite_eq_right lt.ne',ite_eq_left lt]
    exact u

theorem next_diag (A : LDL.Mat (n+1)) : RealDiag (LDL.trailing 64 A) := by
  intro i
  simp [LDL.trailing,LDL.mirror]

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
